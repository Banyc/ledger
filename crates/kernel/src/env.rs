use std::collections::{BTreeMap, BTreeSet};

use ast::{
    Atom, Bind, Body, Def, Formula, Lemma, Name, Opaque, Param, Predicate, SortName, Symbol, Term,
};

use crate::sort::{Scope, Sort, Sorts};
use crate::subst::{Fresh, Instantiation, instantiate, instantiate_term};

/// A lemma's statement, without its proof: what a citation is checked against.
#[derive(Clone)]
pub struct Signature {
    pub params: Vec<Param>,
    pub given: Vec<Formula>,
    pub prove: Formula,
}

/// A symbol's signature as the kernel holds it: the sort of each argument, and the sort of the
/// value the whole application has.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SymbolSignature {
    pub arguments: Vec<Sort>,
    pub result: Sort,
}

impl SymbolSignature {
    fn of(symbol: &Symbol) -> SymbolSignature {
        SymbolSignature {
            arguments: symbol.arguments.iter().map(sort_of_name).collect(),
            result: sort_of_name(&symbol.result),
        }
    }
}

/// The kernel sort a signature's name denotes.
pub(crate) fn sort_of_name(name: &SortName) -> Sort {
    match name {
        SortName::Int => Sort::Int,
        SortName::Rat => Sort::Rat,
        SortName::Real => Sort::Real,
        SortName::Complex => Sort::Complex,
        SortName::Any => Sort::Any,
        SortName::Seq(inner) => Sort::Seq(Box::new(sort_of_name(inner))),
        SortName::Opaque(name) => Sort::Opaque(name.clone()),
    }
}

/// The sort of the set constant a carrier names: `Group` as a term is the set of its elements, so a
/// quantifier or a membership over it has the carrier's own sort.
pub(crate) fn set_constant(name: &Name) -> Sort {
    Sort::Set(Box::new(Sort::Opaque(name.clone())))
}

/// Every declaration read so far: a definition is a macro, so nothing here is an assumption.
#[derive(Default)]
pub struct Env {
    defs: BTreeMap<Name, Def>,
    scoped: Vec<BTreeMap<Name, Def>>,
    lemmas: BTreeMap<Name, Signature>,
    symbols: BTreeMap<Name, SymbolSignature>,
    predicates: BTreeMap<Name, Vec<Sort>>,
    /// The declared carriers: a name that is both a sort and the set constant of its elements.
    carriers: BTreeSet<Name>,
    /// The predicate parameters of the lemma being checked: a name and its arity.
    parameters: Vec<BTreeMap<Name, usize>>,
}

impl Env {
    /// A definition may name this tree's statements and sets, and nothing may reuse its name.
    pub fn define(&mut self, def: &Def, bound: &[Name]) -> Result<(), String> {
        if def
            .params
            .iter()
            .any(|param| matches!(param, Param::Predicate { .. }))
        {
            return Err(format!(
                "def {}: a predicate parameter belongs to a lemma, not a macro",
                def.name
            ));
        }
        self.refuse_reused(&def.name, bound)?;
        let mut resolved = def.clone();
        resolved.body = self.resolve_body(def)?;
        match self.scoped.last_mut() {
            Some(scope) => {
                scope.insert(def.name.clone(), resolved);
            }
            None => {
                self.defs.insert(def.name.clone(), resolved);
            }
        }
        Ok(())
    }

    /// Refuse a name already carried by a declaration, or a variable in scope.
    fn refuse_reused(&self, name: &str, bound: &[Name]) -> Result<(), String> {
        if self.taken(name) || bound.iter().any(|held| held == name) {
            return Err(format!(
                "{name} is already a name, so it cannot be defined again"
            ));
        }
        Ok(())
    }

    /// Whether a name already belongs to a declaration: a definition, a lemma, a symbol, a
    /// predicate, or a carrier, whose name is both a sort and a set constant. The one read of a
    /// name the environment owns.
    fn taken(&self, name: &str) -> bool {
        self.defines(name)
            || self.lemmas.contains_key(name)
            || self.symbols.contains_key(name)
            || self.predicates.contains_key(name)
            || self.carriers.contains(name)
    }

    /// Record a symbol's signature. A symbol is a name no declaration may reuse, and its signature
    /// is all there is to it: nothing in the tree justifies a symbol, so nothing is unfolded.
    pub fn declare_symbol(&mut self, symbol: &Symbol) -> Result<(), String> {
        let name = &symbol.name;
        if self.taken(name) {
            return Err(format!(
                "{name} is already a name, so it cannot be declared as a symbol"
            ));
        }
        self.symbols
            .insert(name.clone(), SymbolSignature::of(symbol));
        Ok(())
    }

    /// Record a predicate's signature. A predicate is trusted to denote a relation of its signature,
    /// so it is part of the trusted base like a symbol, and its application is a statement.
    pub fn declare_predicate(&mut self, predicate: &Predicate) -> Result<(), String> {
        let name = &predicate.name;
        if self.taken(name) {
            return Err(format!(
                "{name} is already a name, so it cannot be declared as a predicate"
            ));
        }
        let arguments = predicate.arguments.iter().map(sort_of_name).collect();
        self.predicates.insert(name.clone(), arguments);
        Ok(())
    }

    /// Record a declared carrier. Its name is a sort a signature may take and the set constant its
    /// elements belong to, so no other declaration and no binder may claim it.
    pub fn declare_opaque(&mut self, opaque: &Opaque) -> Result<(), String> {
        let name = &opaque.name;
        if self.taken(name) {
            return Err(format!(
                "{name} is already a name, so it cannot be declared as an opaque sort"
            ));
        }
        self.carriers.insert(name.clone());
        Ok(())
    }

    /// Whether a name is a declared carrier, whose set constant a term of that sort names.
    pub fn is_carrier(&self, name: &str) -> bool {
        self.carriers.contains(name)
    }

    /// The signature a predicate was declared with, and `None` for a name that is not one.
    pub fn predicate(&self, name: &str) -> Option<&[Sort]> {
        self.predicates.get(name).map(Vec::as_slice)
    }

    /// A lemma's predicate parameters become names an application may use, for as long as that
    /// lemma's statements and proof are checked.
    pub fn open_parameters(&mut self, params: &[Param]) {
        let table = params
            .iter()
            .filter_map(|param| match param {
                Param::Predicate { name, arity } => Some((name.clone(), *arity)),
                Param::Value(_) => None,
            })
            .collect();
        self.parameters.push(table);
    }

    pub fn close_parameters(&mut self) {
        self.parameters.pop();
    }

    /// The arity a lemma's predicate parameter takes, and `None` for a name that is not one.
    pub fn parameter(&self, name: &str) -> Option<usize> {
        self.parameters
            .iter()
            .rev()
            .find_map(|table| table.get(name).copied())
    }

    /// The signature a symbol was declared with, and `None` for a name that is not one.
    pub fn symbol(&self, name: &str) -> Option<&SymbolSignature> {
        self.symbols.get(name)
    }

    pub fn is_symbol(&self, name: &str) -> bool {
        self.symbols.contains_key(name)
    }

    /// A definition's body with every earlier definition unfolded.
    fn resolve_body(&self, def: &Def) -> Result<Body, String> {
        Ok(match &def.body {
            Body::Formula(body) => {
                if crate::subst::mentions(body, &def.name) {
                    return Err(format!("def {} mentions itself", def.name));
                }
                Body::Formula(self.normalize(body)?)
            }
            Body::Term(body) => {
                if crate::subst::term_names(body).contains(&def.name) {
                    return Err(format!("def {} mentions itself", def.name));
                }
                Body::Term(self.normalize_term(body)?)
            }
        })
    }

    pub fn open_scope(&mut self) {
        self.scoped.push(BTreeMap::new());
    }

    pub fn close_scope(&mut self) {
        self.scoped.pop();
    }

    /// Every lemma becomes citable before any proof is checked, so a use site may come first.
    pub fn register_lemma(&mut self, lemma: &Lemma) -> Result<(), String> {
        if self.lemmas.contains_key(&lemma.name) {
            return Err(format!("{} is declared twice", lemma.name));
        }
        if self.taken(&lemma.name) {
            return Err(format!(
                "{} is already a name, so it cannot be declared as a lemma",
                lemma.name
            ));
        }
        self.lemmas.insert(
            lemma.name.clone(),
            Signature {
                params: lemma.params.clone(),
                given: lemma
                    .given
                    .iter()
                    .map(|given| given.formula.clone())
                    .collect(),
                prove: lemma.prove.clone(),
            },
        );
        Ok(())
    }

    pub fn defines(&self, name: &str) -> bool {
        self.defs.contains_key(name)
            || self
                .scoped
                .iter()
                .rev()
                .any(|scope| scope.contains_key(name))
    }

    fn def(&self, name: &str) -> Option<&Def> {
        self.scoped
            .iter()
            .rev()
            .find_map(|scope| scope.get(name))
            .or_else(|| self.defs.get(name))
    }

    pub fn lemma(&self, name: &str) -> Option<&Signature> {
        self.lemmas.get(name)
    }

    /// A definition's body with its parameters replaced by the arguments given.
    fn unfold(&self, name: &str, args: &[Term], body: &Body) -> Result<Body, String> {
        let Some(def) = self.def(name) else {
            return Err(format!("{name} is not defined"));
        };
        if def.params.len() != args.len() {
            return Err(format!(
                "def {name} takes {} arguments, not {}",
                def.params.len(),
                args.len()
            ));
        }
        let mut formals = Vec::with_capacity(args.len());
        for (param, arg) in def.params.iter().zip(args) {
            let Param::Value(variable) = param else {
                return Err(format!("def {name}: a macro takes values only"));
            };
            formals.push((variable.as_str(), arg));
        }
        let mut fresh = Fresh::default();
        match body {
            Body::Formula(formula) => {
                let params: Vec<(&str, Instantiation)> = formals
                    .iter()
                    .map(|(variable, arg)| (*variable, Instantiation::Value((*arg).clone())))
                    .collect();
                Ok(Body::Formula(instantiate(formula, &params, &mut fresh)?))
            }
            Body::Term(term) => Ok(Body::Term(instantiate_term(term, &formals, &mut fresh)?)),
        }
    }

    /// Unfold every definition and reduce every sequence operation, so a statement never compares
    /// a macro against its body and a sequence law is the identity it reduces to.
    pub fn normalize(&self, formula: &Formula) -> Result<Formula, String> {
        self.normalize_with(formula, true)
    }

    /// Unfold every definition but leave the sequence operations unreduced. The sort gate reads
    /// this, so the `Seq Rat` argument of `product(cons(1/3, nil))` is still visible and refused:
    /// the reduction to `1/3 * 1` sorts as a `Rat`, and the refusal would be lost.
    pub fn normalize_shallow(&self, formula: &Formula) -> Result<Formula, String> {
        self.normalize_with(formula, false)
    }

    fn normalize_with(&self, formula: &Formula, reduce: bool) -> Result<Formula, String> {
        match formula {
            Formula::Atom(Atom::Call(name, args)) => {
                let Some(def) = self.def(name) else {
                    return Ok(Formula::Atom(Atom::Call(
                        name.clone(),
                        args.iter()
                            .map(|arg| self.normalize_term_with(arg, reduce))
                            .collect::<Result<_, _>>()?,
                    )));
                };
                let Body::Formula(body) = self.unfold(name, args, &def.body.clone())? else {
                    return Err(format!("{name} is a set, not a statement"));
                };
                self.normalize_with(&body, reduce)
            }
            Formula::Atom(atom) => Ok(Formula::Atom(self.normalize_atom(atom, reduce)?)),
            Formula::Not(inner) => Ok(Formula::Not(self.normalize_with(inner, reduce)?.boxed())),
            Formula::And(a, b) => Ok(Formula::And(
                self.normalize_with(a, reduce)?.boxed(),
                self.normalize_with(b, reduce)?.boxed(),
            )),
            Formula::Or(a, b) => Ok(Formula::Or(
                self.normalize_with(a, reduce)?.boxed(),
                self.normalize_with(b, reduce)?.boxed(),
            )),
            Formula::Imply(a, b) => Ok(Formula::Imply(
                self.normalize_with(a, reduce)?.boxed(),
                self.normalize_with(b, reduce)?.boxed(),
            )),
            Formula::All(bind) => Ok(Formula::All(self.normalize_bind(bind, reduce)?)),
            Formula::Some(bind) => Ok(Formula::Some(self.normalize_bind(bind, reduce)?)),
        }
    }

    fn normalize_bind(&self, bind: &Bind, reduce: bool) -> Result<Bind, String> {
        Ok(Bind {
            var: bind.var.clone(),
            set: self.normalize_term_with(&bind.set, reduce)?,
            body: self.normalize_with(&bind.body, reduce)?.boxed(),
        })
    }

    fn normalize_atom(&self, atom: &Atom, reduce: bool) -> Result<Atom, String> {
        Ok(match atom {
            Atom::Eq(a, b) => Atom::Eq(
                self.normalize_term_with(a, reduce)?,
                self.normalize_term_with(b, reduce)?,
            ),
            Atom::Lt(a, b) => Atom::Lt(
                self.normalize_term_with(a, reduce)?,
                self.normalize_term_with(b, reduce)?,
            ),
            Atom::In(a, b) => Atom::In(
                self.normalize_term_with(a, reduce)?,
                self.normalize_term_with(b, reduce)?,
            ),
            Atom::Call(name, args) => Atom::Call(
                name.clone(),
                args.iter()
                    .map(|arg| self.normalize_term_with(arg, reduce))
                    .collect::<Result<_, _>>()?,
            ),
            Atom::Falsum => Atom::Falsum,
        })
    }

    /// Unfold every definition and reduce every sequence operation.
    pub fn normalize_term(&self, term: &Term) -> Result<Term, String> {
        self.normalize_term_with(term, true)
    }

    /// Unfold every definition but leave the sequence operations unreduced.
    pub fn normalize_term_shallow(&self, term: &Term) -> Result<Term, String> {
        self.normalize_term_with(term, false)
    }

    fn normalize_term_with(&self, term: &Term, reduce: bool) -> Result<Term, String> {
        Ok(match term {
            Term::Var(name) => match self.def(name) {
                Some(def) => {
                    let Body::Term(body) = self.unfold(name, &[], &def.body.clone())? else {
                        return Err(format!("{name} is a statement, not a set"));
                    };
                    self.normalize_term_with(&body, reduce)?
                }
                None if self.is_symbol(name) => Term::Apply(name.clone(), Vec::new()),
                None if self.is_carrier(name) => Term::Opaque(name.clone()),
                None => Term::Var(name.clone()),
            },
            Term::Call(name, args) => {
                let Some(def) = self.def(name) else {
                    if self.is_symbol(name) {
                        return Ok(Term::Apply(
                            name.clone(),
                            args.iter()
                                .map(|arg| self.normalize_term_with(arg, reduce))
                                .collect::<Result<_, _>>()?,
                        ));
                    }
                    return Err(format!("{name} is not a set"));
                };
                let Body::Term(body) = self.unfold(name, args, &def.body.clone())? else {
                    return Err(format!("{name} is a statement, not a set"));
                };
                self.normalize_term_with(&body, reduce)?
            }
            Term::Apply(name, args) => Term::Apply(
                name.clone(),
                args.iter()
                    .map(|arg| self.normalize_term_with(arg, reduce))
                    .collect::<Result<_, _>>()?,
            ),
            Term::Int(value) => Term::Int(*value),
            Term::Rat(value) => Term::Rat(*value),
            Term::Imag(value) => Term::Imag(*value),
            Term::Ints => Term::Ints,
            Term::Rats => Term::Rats,
            Term::Reals => Term::Reals,
            Term::Complexes => Term::Complexes,
            Term::Any => Term::Any,
            Term::Opaque(name) => Term::Opaque(name.clone()),
            Term::Empty => Term::Empty,
            Term::Add(a, b) => Term::Add(
                self.normalize_term_with(a, reduce)?.boxed(),
                self.normalize_term_with(b, reduce)?.boxed(),
            ),
            Term::Sub(a, b) => Term::Sub(
                self.normalize_term_with(a, reduce)?.boxed(),
                self.normalize_term_with(b, reduce)?.boxed(),
            ),
            Term::Mul(a, b) => Term::Mul(
                self.normalize_term_with(a, reduce)?.boxed(),
                self.normalize_term_with(b, reduce)?.boxed(),
            ),
            Term::Union(a, b) => Term::Union(
                self.normalize_term_with(a, reduce)?.boxed(),
                self.normalize_term_with(b, reduce)?.boxed(),
            ),
            Term::Inter(a, b) => Term::Inter(
                self.normalize_term_with(a, reduce)?.boxed(),
                self.normalize_term_with(b, reduce)?.boxed(),
            ),
            Term::Power(inner) => Term::Power(self.normalize_term_with(inner, reduce)?.boxed()),
            Term::Comprehend(bind) => {
                let bind = self.normalize_bind(bind, reduce)?;
                Term::Comprehend(Box::new(bind))
            }
            Term::Seq(sort) => Term::Seq(sort.clone()),
            Term::Nil => Term::Nil,
            Term::Cons(head, tail) => Term::Cons(
                self.normalize_term_with(head, reduce)?.boxed(),
                self.normalize_term_with(tail, reduce)?.boxed(),
            ),
            Term::Product(inner) => {
                let inner = self.normalize_term_with(inner, reduce)?;
                match (reduce, inner) {
                    (false, inner) => Term::Product(inner.boxed()),
                    (true, Term::Nil) => Term::Int(1),
                    (true, Term::Cons(head, tail)) => self.normalize_term_with(
                        &Term::Mul(head, Term::Product(tail).boxed()),
                        reduce,
                    )?,
                    (true, other) => Term::Product(other.boxed()),
                }
            }
            Term::Length(inner) => {
                let inner = self.normalize_term_with(inner, reduce)?;
                match (reduce, inner) {
                    (false, inner) => Term::Length(inner.boxed()),
                    (true, Term::Nil) => Term::Int(0),
                    (true, Term::Cons(_, tail)) => self.normalize_term_with(
                        &Term::Add(Term::Int(1).boxed(), Term::Length(tail).boxed()),
                        reduce,
                    )?,
                    (true, other) => Term::Length(other.boxed()),
                }
            }
            Term::Nth(list, index) => {
                let list = self.normalize_term_with(list, reduce)?;
                let index = self.normalize_term_with(index, reduce)?;
                match (reduce, list) {
                    (false, list) => Term::Nth(list.boxed(), index.boxed()),
                    (true, Term::Cons(head, tail)) => {
                        match index {
                            Term::Int(0) => *head,
                            Term::Add(a, b) => match (*a, *b) {
                                (Term::Int(1), rest) => self
                                    .normalize_term_with(&Term::Nth(tail, rest.boxed()), reduce)?,
                                (rest, Term::Int(1)) => self
                                    .normalize_term_with(&Term::Nth(tail, rest.boxed()), reduce)?,
                                (a, b) => Term::Nth(
                                    Term::Cons(head, tail).boxed(),
                                    Term::Add(a.boxed(), b.boxed()).boxed(),
                                ),
                            },
                            index => Term::Nth(Term::Cons(head, tail).boxed(), index.boxed()),
                        }
                    }
                    (true, list) => Term::Nth(list.boxed(), index.boxed()),
                }
            }
            Term::Append(left, right) => {
                let left = self.normalize_term_with(left, reduce)?;
                let right = self.normalize_term_with(right, reduce)?;
                match (reduce, left) {
                    (false, left) => Term::Append(left.boxed(), right.boxed()),
                    (true, Term::Nil) => right,
                    (true, Term::Cons(head, tail)) => self.normalize_term_with(
                        &Term::Cons(head, Term::Append(tail, right.boxed()).boxed()),
                        reduce,
                    )?,
                    (true, left) => Term::Append(left.boxed(), right.boxed()),
                }
            }
        })
    }
}

/// What an elaboration unified, as it walked: the sort of each term, and the sort a relation's
/// literal operand fills. A translation reads these rather than asking again, because a second walk
/// would mint a sort the enclosing `unify` never met.
pub trait Recording {
    fn term(&mut self, term: &Term, sort: &Sort);
    fn relation(&mut self, atom: &Atom, sort: &Sort);
}

/// An elaboration that records nothing: what the replay passes, since it never translates.
pub struct Quiet;

impl Recording for Quiet {
    fn term(&mut self, _: &Term, _: &Sort) {}
    fn relation(&mut self, _: &Atom, _: &Sort) {}
}

/// The sorts one declaration's elaboration gave, by the identity of the node it gave them to. The
/// statement is elaborated and translated without being rebuilt, so a node's address is its
/// identity; a node with no entry is a refusal, never a guessed sort.
#[derive(Default)]
pub struct Recorded {
    terms: BTreeMap<usize, Sort>,
    relations: BTreeMap<usize, Sort>,
}

impl Recording for Recorded {
    fn term(&mut self, term: &Term, sort: &Sort) {
        self.terms.insert(address(term), sort.clone());
    }

    fn relation(&mut self, atom: &Atom, sort: &Sort) {
        self.relations.insert(address(atom), sort.clone());
    }
}

impl Recorded {
    /// The sort the elaboration gave this term, resolved through the file's `Sorts`.
    pub fn term(&self, term: &Term, sorts: &mut Sorts) -> Option<Sort> {
        self.terms.get(&address(term)).map(|sort| sorts.find(sort))
    }

    /// The sort the elaboration gave this relation's literal operand.
    pub fn relation(&self, atom: &Atom, sorts: &mut Sorts) -> Option<Sort> {
        self.relations
            .get(&address(atom))
            .map(|sort| sorts.find(sort))
    }
}

fn address<T>(node: &T) -> usize {
    node as *const T as usize
}

/// The sort of a term: `+`, `-`, `*`, `=` and `<` embed a number into the wider number, and every
/// other shape unifies what it forces.
pub fn sort_of(
    term: &Term,
    scope: &Scope,
    env: &Env,
    sorts: &mut Sorts,
    recorded: &mut dyn Recording,
) -> Result<Sort, String> {
    let sort = sort_of_unrecorded(term, scope, env, sorts, recorded)?;
    recorded.term(term, &sort);
    Ok(sort)
}

fn sort_of_unrecorded(
    term: &Term,
    scope: &Scope,
    env: &Env,
    sorts: &mut Sorts,
    recorded: &mut dyn Recording,
) -> Result<Sort, String> {
    Ok(match term {
        Term::Int(_) => Sort::Int,
        Term::Rat(_) => Sort::Rat,
        Term::Imag(_) => Sort::Complex,
        Term::Var(name) => match scope.sort(name) {
            Some(sort) => sort.clone(),
            None => return Err(format!("{name} is not in scope")),
        },
        Term::Call(name, _) => return Err(format!("{name} is not unfolded")),
        Term::Apply(name, args) => {
            let Some(signature) = env.symbol(name) else {
                return Err(format!("{name} is not a symbol"));
            };
            if signature.arguments.len() != args.len() {
                return Err(format!(
                    "symbol {name} takes {} arguments, not {}",
                    signature.arguments.len(),
                    args.len()
                ));
            }
            for (index, (argument, wanted)) in args.iter().zip(&signature.arguments).enumerate() {
                let found = sort_of(argument, scope, env, sorts, recorded)?;
                let found = sorts.find(&found);
                sorts.unify(&found, wanted).map_err(|_| {
                    format!(
                        "symbol {name} argument {position} has sort {found}, and its signature says \
                         {wanted}",
                        position = index + 1,
                    )
                })?;
            }
            signature.result.clone()
        }
        Term::Ints => Sort::Set(Box::new(Sort::Int)),
        Term::Rats => Sort::Set(Box::new(Sort::Rat)),
        Term::Reals => Sort::Set(Box::new(Sort::Real)),
        Term::Complexes => Sort::Set(Box::new(Sort::Complex)),
        Term::Any => Sort::Set(Box::new(Sort::Any)),
        Term::Opaque(name) => set_constant(name),
        Term::Empty => Sort::Set(Box::new(sorts.fresh())),
        Term::Add(a, b) | Term::Mul(a, b) => {
            let a = sort_of(a, scope, env, sorts, recorded)?;
            let b = sort_of(b, scope, env, sorts, recorded)?;
            let found = sorts.embed(&a, &b)?;
            sorts.numeric(&found, false)?;
            found
        }
        Term::Sub(a, b) => {
            let a = sort_of(a, scope, env, sorts, recorded)?;
            let b = sort_of(b, scope, env, sorts, recorded)?;
            sorts.embed(&a, &b)?
        }
        Term::Union(a, b) | Term::Inter(a, b) => {
            let a = sort_of(a, scope, env, sorts, recorded)?;
            let b = sort_of(b, scope, env, sorts, recorded)?;
            sorts.unify(&a, &b)?;
            sorts.find(&a)
        }
        Term::Power(inner) => Sort::Set(Box::new(sort_of(inner, scope, env, sorts, recorded)?)),
        Term::Seq(sort) => Sort::Set(Box::new(Sort::Seq(Box::new(sort_of_name(sort))))),
        Term::Nil => Sort::Seq(Box::new(sorts.fresh())),
        Term::Cons(head, tail) => {
            let element = sort_of(head, scope, env, sorts, recorded)?;
            let element = sorts.find(&element);
            let rest = sort_of(tail, scope, env, sorts, recorded)?;
            let rest = sorts.find(&rest);
            sorts
                .unify(&rest, &Sort::Seq(Box::new(element.clone())))
                .map_err(|_| {
                    format!("cons takes a tail of sequence {element}, and its tail is {rest}")
                })?;
            Sort::Seq(Box::new(element))
        }
        Term::Product(inner) => {
            let element = sequence_element(inner, scope, env, sorts, recorded)?;
            sorts.unify(&element, &Sort::Int).map_err(|_| {
                format!("product takes a sequence of Int, and `{inner}` is a sequence of {element}")
            })?;
            Sort::Int
        }
        Term::Length(inner) => {
            sequence_element(inner, scope, env, sorts, recorded)?;
            Sort::Int
        }
        Term::Nth(list, index) => {
            let element = sequence_element(list, scope, env, sorts, recorded)?;
            let at = sort_of(index, scope, env, sorts, recorded)?;
            let at = sorts.find(&at);
            sorts
                .unify(&at, &Sort::Int)
                .map_err(|_| format!("nth takes an Int index, and `{index}` is {at}"))?;
            element
        }
        Term::Append(left, right) => {
            let element = sequence_element(left, scope, env, sorts, recorded)?;
            let other = sort_of(right, scope, env, sorts, recorded)?;
            let other = sorts.find(&other);
            sorts
                .unify(&other, &Sort::Seq(Box::new(element.clone())))
                .map_err(|_| {
                    format!("append takes two sequences of one sort, and `{right}` is {other}")
                })?;
            Sort::Seq(Box::new(element))
        }
        Term::Comprehend(bind) => {
            let set = sort_of(&bind.set, scope, env, sorts, recorded)?;
            let element = sorts.as_set(&set)?;
            let mut inner = scope.clone();
            inner.bind(bind.var.clone(), element.clone());
            well_sorted(&bind.body, &inner, env, sorts, recorded)?;
            Sort::Set(Box::new(element))
        }
    })
}

/// The element sort of a sequence term, or a refusal naming what the term is instead.
fn sequence_element(
    term: &Term,
    scope: &Scope,
    env: &Env,
    sorts: &mut Sorts,
    recorded: &mut dyn Recording,
) -> Result<Sort, String> {
    let found = sort_of(term, scope, env, sorts, recorded)?;
    let found = sorts.find(&found);
    let element = sorts
        .as_seq(&found)
        .map_err(|_| format!("`{term}` is {found}, and not a sequence"))?;
    Ok(sorts.find(&element))
}

/// Whether a statement is well sorted. This is what makes the arithmetic oracle sound: it is only
/// ever asked about integers.
pub fn well_sorted(
    formula: &Formula,
    scope: &Scope,
    env: &Env,
    sorts: &mut Sorts,
    recorded: &mut dyn Recording,
) -> Result<(), String> {
    match formula {
        Formula::Atom(atom) => well_sorted_atom(atom, scope, env, sorts, recorded),
        Formula::Not(inner) => well_sorted(inner, scope, env, sorts, recorded),
        Formula::And(a, b) | Formula::Or(a, b) | Formula::Imply(a, b) => {
            well_sorted(a, scope, env, sorts, recorded)?;
            well_sorted(b, scope, env, sorts, recorded)
        }
        Formula::All(bind) | Formula::Some(bind) => {
            let set = sort_of(&bind.set, scope, env, sorts, recorded)?;
            let element = sorts.as_set(&set)?;
            let mut inner = scope.clone();
            inner.bind(bind.var.clone(), element);
            well_sorted(&bind.body, &inner, env, sorts, recorded)
        }
    }
}

fn well_sorted_atom(
    atom: &Atom,
    scope: &Scope,
    env: &Env,
    sorts: &mut Sorts,
    recorded: &mut dyn Recording,
) -> Result<(), String> {
    match atom {
        Atom::Eq(a, b) => {
            let a = sort_of(a, scope, env, sorts, recorded)?;
            let b = sort_of(b, scope, env, sorts, recorded)?;
            let found = sorts.embed(&a, &b)?;
            recorded.relation(atom, &found);
            Ok(())
        }
        Atom::Lt(a, b) => {
            let a = sort_of(a, scope, env, sorts, recorded)?;
            let b = sort_of(b, scope, env, sorts, recorded)?;
            let found = sorts.embed(&a, &b)?;
            sorts.numeric(&found, true)?;
            recorded.relation(atom, &found);
            Ok(())
        }
        Atom::In(a, b) => {
            let a = sort_of(a, scope, env, sorts, recorded)?;
            let b = sort_of(b, scope, env, sorts, recorded)?;
            let element = sorts.as_set(&b)?;
            sorts.unify(&a, &element)?;
            recorded.relation(atom, &element);
            Ok(())
        }
        Atom::Call(name, args) => {
            if let Some(arity) = env.parameter(name) {
                if arity != args.len() {
                    return Err(format!(
                        "parameter {name} takes {arity} arguments, not {}",
                        args.len()
                    ));
                }
                for argument in args {
                    sort_of(argument, scope, env, sorts, recorded)?;
                }
                return Ok(());
            }
            if let Some(signature) = env.predicate(name) {
                if signature.len() != args.len() {
                    return Err(format!(
                        "predicate {name} takes {} arguments, not {}",
                        signature.len(),
                        args.len()
                    ));
                }
                for (index, (argument, wanted)) in args.iter().zip(signature).enumerate() {
                    let found = sort_of(argument, scope, env, sorts, recorded)?;
                    let found = sorts.find(&found);
                    sorts.unify(&found, wanted).map_err(|_| {
                        format!(
                            "predicate {name} argument {position} has sort {found}, and its \
                             signature says {wanted}",
                            position = index + 1,
                        )
                    })?;
                }
                return Ok(());
            }
            for arg in args {
                sort_of(arg, scope, env, sorts, recorded)?;
            }
            if env.is_symbol(name) {
                return Err(format!(
                    "{name} is a symbol, and its application is a term, not a statement"
                ));
            }
            if env.defines(name) {
                return Err(format!("{name} is a macro and was not unfolded"));
            }
            if let Some(sort) = scope.sort(name) {
                let kind = match sorts.find(sort) {
                    Sort::Var(_) => format!("{name} names a value, not a statement"),
                    found => format!("{name} is a {found}, not a statement"),
                };
                return Err(kind);
            }
            Err(format!(
                "{name} is in no table: not a predicate, a symbol, a macro, or a lemma parameter, so \
                 its application is not a statement"
            ))
        }
        Atom::Falsum => Ok(()),
    }
}

/// The parameters of a lemma as variables in scope.
pub fn bind_params(lemma: &Lemma, sorts: &mut Sorts) -> Scope {
    let mut scope = Scope::default();
    for param in &lemma.params {
        if let Param::Value(name) = param {
            let sort = sorts.fresh();
            scope.bind(name.clone(), sort);
        }
    }
    scope
}
