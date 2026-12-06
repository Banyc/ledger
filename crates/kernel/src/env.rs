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
        SortName::Set(inner) => Sort::Set(Box::new(sort_of_name(inner))),
        SortName::Opaque(name) => Sort::Opaque(name.clone()),
    }
}

/// The sort of a carrier's set constant: `Group` as a term is the set of its elements, so a
/// quantifier or a membership over it has the carrier's own sort.
pub(crate) fn set_constant(name: &Name) -> Sort {
    set_constant_of(&Term::Opaque(name.clone()))
}

/// The sort of a term that is a sort's set constant: the sort naming it, one `Set` above, so the
/// universe a quantifier ranges over and the sort it was written for are one fact of the table.
fn set_constant_of(term: &Term) -> Sort {
    let sort = ast::sort::constant_sort(term).expect("a set constant names one sort");
    Sort::Set(Box::new(sort_of_name(&sort)))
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
                Param::Value { .. } => None,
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
            let Param::Value { name: variable, .. } = param else {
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
        let unfolded = self.unfold_term(term)?;
        Ok(if reduce {
            crate::reduce::term(&unfolded)
        } else {
            unfolded
        })
    }

    /// Unfold every definition in a term, leaving the sequence operations to `reduce`.
    fn unfold_term(&self, term: &Term) -> Result<Term, String> {
        Ok(match term {
            Term::Var(name) => match self.def(name) {
                Some(def) => {
                    let Body::Term(body) = self.unfold(name, &[], &def.body.clone())? else {
                        return Err(format!("{name} is a statement, not a set"));
                    };
                    self.unfold_term(&body)?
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
                                .map(|arg| self.unfold_term(arg))
                                .collect::<Result<_, _>>()?,
                        ));
                    }
                    return Err(format!("{name} is not a set"));
                };
                let Body::Term(body) = self.unfold(name, args, &def.body.clone())? else {
                    return Err(format!("{name} is a statement, not a set"));
                };
                self.unfold_term(&body)?
            }
            Term::Apply(name, args) => Term::Apply(
                name.clone(),
                args.iter()
                    .map(|arg| self.unfold_term(arg))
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
            Term::Add(a, b) => {
                Term::Add(self.unfold_term(a)?.boxed(), self.unfold_term(b)?.boxed())
            }
            Term::Sub(a, b) => {
                Term::Sub(self.unfold_term(a)?.boxed(), self.unfold_term(b)?.boxed())
            }
            Term::Mul(a, b) => {
                Term::Mul(self.unfold_term(a)?.boxed(), self.unfold_term(b)?.boxed())
            }
            Term::Union(a, b) => {
                Term::Union(self.unfold_term(a)?.boxed(), self.unfold_term(b)?.boxed())
            }
            Term::Inter(a, b) => {
                Term::Inter(self.unfold_term(a)?.boxed(), self.unfold_term(b)?.boxed())
            }
            Term::Power(inner) => Term::Power(self.unfold_term(inner)?.boxed()),
            Term::Comprehend(bind) => Term::Comprehend(Box::new(self.unfold_bind(bind)?)),
            Term::Seq(sort) => Term::Seq(sort.clone()),
            Term::Nil => Term::Nil,
            Term::Cons(head, tail) => Term::Cons(
                self.unfold_term(head)?.boxed(),
                self.unfold_term(tail)?.boxed(),
            ),
            Term::Product(inner) => Term::Product(self.unfold_term(inner)?.boxed()),
            Term::Length(inner) => Term::Length(self.unfold_term(inner)?.boxed()),
            Term::Nth(list, index) => Term::Nth(
                self.unfold_term(list)?.boxed(),
                self.unfold_term(index)?.boxed(),
            ),
            Term::Append(left, right) => Term::Append(
                self.unfold_term(left)?.boxed(),
                self.unfold_term(right)?.boxed(),
            ),
            Term::Repeat(head, count) => Term::Repeat(
                self.unfold_term(head)?.boxed(),
                self.unfold_term(count)?.boxed(),
            ),
            Term::Gfold(carrier, op, identity, sequence) => Term::Gfold(
                self.unfold_term(carrier)?.boxed(),
                self.unfold_term(op)?.boxed(),
                self.unfold_term(identity)?.boxed(),
                self.unfold_term(sequence)?.boxed(),
            ),
        })
    }

    /// Unfold every definition in a binder, leaving the sequence operations to `reduce`.
    fn unfold_bind(&self, bind: &Bind) -> Result<Bind, String> {
        Ok(Bind {
            var: bind.var.clone(),
            set: self.unfold_term(&bind.set)?,
            body: self.normalize_with(&bind.body, false)?.boxed(),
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

/// The comparison whose operands a statement's sort is read from: whether it stands alone, under
/// `!`, or on either side of `||`. One reader of the shape, for the sort the emitter writes a
/// statement's goal at; the kernel reads the sort of every relation a statement holds, which is not
/// this question.
pub fn comparison(formula: &Formula) -> Option<&Atom> {
    match formula {
        Formula::Atom(atom @ (Atom::Eq(..) | Atom::Lt(..))) => Some(atom),
        Formula::Not(inner) => comparison(inner),
        Formula::Or(left, right) => comparison(left).or_else(|| comparison(right)),
        _ => None,
    }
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
        Term::Ints
        | Term::Rats
        | Term::Reals
        | Term::Complexes
        | Term::Any
        | Term::Opaque(_)
        | Term::Seq(_) => set_constant_of(term),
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
        Term::Repeat(head, count) => {
            let element = sort_of(head, scope, env, sorts, recorded)?;
            let at = sort_of(count, scope, env, sorts, recorded)?;
            let at = sorts.find(&at);
            sorts
                .unify(&at, &Sort::Int)
                .map_err(|_| format!("repeat takes an Int count, and `{count}` is {at}"))?;
            Sort::Seq(Box::new(element))
        }
        Term::Gfold(carrier, op, identity, sequence) => {
            let element = sequence_element(sequence, scope, env, sorts, recorded)?;
            let at = sort_of(carrier, scope, env, sorts, recorded)?;
            let at = sorts.find(&at);
            sorts
                .unify(&at, &Sort::Set(Box::new(element.clone())))
                .map_err(|_| format!("gfold folds inside a carrier, and `{carrier}` is {at}"))?;
            let at = sort_of(op, scope, env, sorts, recorded)?;
            let at = sorts.find(&at);
            sorts
                .unify(
                    &at,
                    &Sort::Set(Box::new(Sort::Seq(Box::new(element.clone())))),
                )
                .map_err(|_| {
                    format!("gfold folds an operation on sequences, and `{op}` is {at}")
                })?;
            let at = sort_of(identity, scope, env, sorts, recorded)?;
            let at = sorts.find(&at);
            sorts.unify(&at, &element).map_err(|_| {
                format!("gfold takes an identity of the folded sort, and `{identity}` is {at}")
            })?;
            element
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

/// The element a `nth` reads off an empty sequence, per element sort: zero for a number, `{}` for a
/// set, `nil` for a sequence. `None` for a sort with no written default, so the caller refuses an
/// empty `nth` there rather than guessing one.
fn default_element(sort: &Sort) -> Option<Term> {
    match sort {
        Sort::Set(_) => Some(Term::Empty),
        Sort::Seq(_) => Some(Term::Nil),
        _ if sort.is_number() => Some(Term::Int(0)),
        _ => None,
    }
}

/// The formula with every `nth(nil, i)` replaced by the element sort's default, read back from the
/// sort the elaboration recorded. An unsolved sort is kept as written and one with no default
/// element is refused.
pub fn default_formula(
    given: &Formula,
    sorts: &mut Sorts,
    recorded: &Recorded,
) -> Result<Formula, String> {
    Ok(match given {
        Formula::Atom(atom) => Formula::Atom(default_atom(atom, sorts, recorded)?),
        Formula::Not(inner) => Formula::Not(default_formula(inner, sorts, recorded)?.boxed()),
        Formula::And(left, right) => Formula::And(
            default_formula(left, sorts, recorded)?.boxed(),
            default_formula(right, sorts, recorded)?.boxed(),
        ),
        Formula::Or(left, right) => Formula::Or(
            default_formula(left, sorts, recorded)?.boxed(),
            default_formula(right, sorts, recorded)?.boxed(),
        ),
        Formula::Imply(left, right) => Formula::Imply(
            default_formula(left, sorts, recorded)?.boxed(),
            default_formula(right, sorts, recorded)?.boxed(),
        ),
        Formula::All(bind) => Formula::All(default_bind(bind, sorts, recorded)?),
        Formula::Some(bind) => Formula::Some(default_bind(bind, sorts, recorded)?),
    })
}

fn default_bind(bind: &Bind, sorts: &mut Sorts, recorded: &Recorded) -> Result<Bind, String> {
    Ok(Bind {
        var: bind.var.clone(),
        set: default_term(&bind.set, sorts, recorded)?,
        body: default_formula(&bind.body, sorts, recorded)?.boxed(),
    })
}

fn default_atom(atom: &Atom, sorts: &mut Sorts, recorded: &Recorded) -> Result<Atom, String> {
    Ok(match atom {
        Atom::Eq(left, right) => Atom::Eq(
            default_term(left, sorts, recorded)?,
            default_term(right, sorts, recorded)?,
        ),
        Atom::Lt(left, right) => Atom::Lt(
            default_term(left, sorts, recorded)?,
            default_term(right, sorts, recorded)?,
        ),
        Atom::In(left, right) => Atom::In(
            default_term(left, sorts, recorded)?,
            default_term(right, sorts, recorded)?,
        ),
        Atom::Call(name, args) => Atom::Call(
            name.clone(),
            args.iter()
                .map(|arg| default_term(arg, sorts, recorded))
                .collect::<Result<_, _>>()?,
        ),
        Atom::Falsum => Atom::Falsum,
    })
}

/// The term with every `nth(nil, i)` replaced by the element sort's default, as `default_formula`.
pub fn default_term(given: &Term, sorts: &mut Sorts, recorded: &Recorded) -> Result<Term, String> {
    Ok(match given {
        Term::Nth(list, index) => {
            let list = default_term(list, sorts, recorded)?;
            let index = default_term(index, sorts, recorded)?;
            match list {
                Term::Nil => out_of_range(given, sorts, recorded)?
                    .unwrap_or(Term::Nth(Term::Nil.boxed(), index.boxed())),
                list => Term::Nth(list.boxed(), index.boxed()),
            }
        }
        Term::Call(name, args) => Term::Call(name.clone(), default_terms(args, sorts, recorded)?),
        Term::Apply(name, args) => Term::Apply(name.clone(), default_terms(args, sorts, recorded)?),
        term => fold_term(term, sorts, recorded)?,
    })
}

/// The default a `nth` reads off an empty list, from the sort the elaboration gave that `nth`.
fn out_of_range(
    given: &Term,
    sorts: &mut Sorts,
    recorded: &Recorded,
) -> Result<Option<Term>, String> {
    let Some(at) = recorded.term(given, sorts) else {
        return Ok(None);
    };
    match default_element(&at) {
        Some(default) => Ok(Some(default)),
        None if matches!(at, Sort::Any | Sort::Opaque(_)) => Err(format!(
            "nth of an empty sequence has no default at {at}: that sort has no default element"
        )),
        None => Ok(None),
    }
}

fn default_terms(
    args: &[Term],
    sorts: &mut Sorts,
    recorded: &Recorded,
) -> Result<Vec<Term>, String> {
    args.iter()
        .map(|arg| default_term(arg, sorts, recorded))
        .collect()
}

/// Every term whose parts may hold a `nth`, rebuilt from those parts; a term with no parts is
/// itself.
fn fold_term(given: &Term, sorts: &mut Sorts, recorded: &Recorded) -> Result<Term, String> {
    Ok(match given {
        Term::Add(left, right) => Term::Add(
            default_term(left, sorts, recorded)?.boxed(),
            default_term(right, sorts, recorded)?.boxed(),
        ),
        Term::Sub(left, right) => Term::Sub(
            default_term(left, sorts, recorded)?.boxed(),
            default_term(right, sorts, recorded)?.boxed(),
        ),
        Term::Mul(left, right) => Term::Mul(
            default_term(left, sorts, recorded)?.boxed(),
            default_term(right, sorts, recorded)?.boxed(),
        ),
        Term::Union(left, right) => Term::Union(
            default_term(left, sorts, recorded)?.boxed(),
            default_term(right, sorts, recorded)?.boxed(),
        ),
        Term::Inter(left, right) => Term::Inter(
            default_term(left, sorts, recorded)?.boxed(),
            default_term(right, sorts, recorded)?.boxed(),
        ),
        Term::Power(inner) => Term::Power(default_term(inner, sorts, recorded)?.boxed()),
        Term::Comprehend(bind) => Term::Comprehend(Box::new(default_bind(bind, sorts, recorded)?)),
        Term::Cons(head, tail) => Term::Cons(
            default_term(head, sorts, recorded)?.boxed(),
            default_term(tail, sorts, recorded)?.boxed(),
        ),
        Term::Product(inner) => Term::Product(default_term(inner, sorts, recorded)?.boxed()),
        Term::Length(inner) => Term::Length(default_term(inner, sorts, recorded)?.boxed()),
        Term::Append(left, right) => Term::Append(
            default_term(left, sorts, recorded)?.boxed(),
            default_term(right, sorts, recorded)?.boxed(),
        ),
        Term::Repeat(head, count) => Term::Repeat(
            default_term(head, sorts, recorded)?.boxed(),
            default_term(count, sorts, recorded)?.boxed(),
        ),
        Term::Gfold(carrier, op, identity, sequence) => Term::Gfold(
            default_term(carrier, sorts, recorded)?.boxed(),
            default_term(op, sorts, recorded)?.boxed(),
            default_term(identity, sorts, recorded)?.boxed(),
            default_term(sequence, sorts, recorded)?.boxed(),
        ),
        terms => terms.clone(),
    })
}

/// The formula unfolded, sort-checked, its `nth` defaults written, and reduced. The elaboration
/// records each term's sort as it unifies, so the default a `nth` off an empty sequence reads is
/// the sort's, never a guess.
pub fn elaborate(
    formula: &Formula,
    scope: &Scope,
    env: &Env,
    sorts: &mut Sorts,
) -> Result<Formula, String> {
    let once = pass(formula, scope, env, sorts)?;
    pass(&once, scope, env, sorts)
}

/// One unfolding, sort check, defaulting and reduction. The second reads a statement the first has
/// reduced, so an out-of-range literal index lands on the `nil` the default is written off.
fn pass(formula: &Formula, scope: &Scope, env: &Env, sorts: &mut Sorts) -> Result<Formula, String> {
    let shallow = env.normalize_shallow(formula)?;
    let mut recorded = Recorded::default();
    well_sorted(&shallow, scope, env, sorts, &mut recorded)?;
    let written = default_formula(&shallow, sorts, &recorded)?;
    env.normalize(&written)
}

/// `elaborate` with every free variable the scope does not hold bound to a fresh sort. A formula a
/// rule builds by substitution carries the step's own binders free, and its `nth` defaults are the
/// ones the statement's elaboration wrote.
pub fn elaborate_open(
    formula: &Formula,
    scope: &Scope,
    env: &Env,
    sorts: &mut Sorts,
) -> Result<Formula, String> {
    let mut inner = scope.clone();
    for name in crate::subst::free_vars(formula) {
        if inner.sort(&name).is_none() {
            let sort = sorts.fresh();
            inner.bind(name, sort);
        }
    }
    elaborate(formula, &inner, env, sorts)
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
                let mut applied = Vec::new();
                for argument in args {
                    applied.push(sort_of(argument, scope, env, sorts, recorded)?);
                }
                sorts.applied(name, applied);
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

/// Bind each value parameter in `scope`: at the sort it declares, or at a fresh `?n` a use pins. A
/// declared sort is the elaboration's claim to hold, so a use that wants another sort meets the
/// declared one in `Sorts::unify` instead of deciding the parameter.
pub fn bind_params(scope: &mut Scope, params: &[Param], sorts: &mut Sorts) {
    for param in params {
        let Param::Value { name, sort } = param else {
            continue;
        };
        let sort = match sort {
            Some(declared) => sort_of_name(declared),
            None => sorts.fresh(),
        };
        scope.bind(name.clone(), sort);
    }
}
