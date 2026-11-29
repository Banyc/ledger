use std::collections::BTreeMap;

use ast::{Atom, Bind, Body, Def, Formula, Lemma, Name, Param, Predicate, SortName, Symbol, Term};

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
    }
}

/// Every declaration read so far. A definition is a macro, so nothing here is an assumption; a
/// symbol is trusted, so its signature is recorded whole.
#[derive(Default)]
pub struct Env {
    defs: BTreeMap<Name, Def>,
    scoped: Vec<BTreeMap<Name, Def>>,
    lemmas: BTreeMap<Name, Signature>,
    symbols: BTreeMap<Name, SymbolSignature>,
    predicates: BTreeMap<Name, Vec<Sort>>,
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

    /// Refuse a name already carried by a definition, a lemma, a symbol, or a variable in scope.
    fn refuse_reused(&self, name: &str, bound: &[Name]) -> Result<(), String> {
        if self.defines(name)
            || self.lemmas.contains_key(name)
            || self.symbols.contains_key(name)
            || self.predicates.contains_key(name)
            || bound.iter().any(|held| held == name)
        {
            return Err(format!(
                "{name} is already a name, so it cannot be defined again"
            ));
        }
        Ok(())
    }

    /// Record a symbol's signature. A symbol is a name no declaration may reuse, and its signature
    /// is all there is to it: nothing in the tree justifies a symbol, so nothing is unfolded.
    pub fn declare_symbol(&mut self, symbol: &Symbol) -> Result<(), String> {
        let name = &symbol.name;
        if self.defines(name)
            || self.lemmas.contains_key(name)
            || self.symbols.contains_key(name)
            || self.predicates.contains_key(name)
        {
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
        if self.defines(name)
            || self.lemmas.contains_key(name)
            || self.symbols.contains_key(name)
            || self.predicates.contains_key(name)
        {
            return Err(format!(
                "{name} is already a name, so it cannot be declared as a predicate"
            ));
        }
        let arguments = predicate.arguments.iter().map(sort_of_name).collect();
        self.predicates.insert(name.clone(), arguments);
        Ok(())
    }

    /// The signature a predicate was declared with, and `None` for a name that is not one.
    pub fn predicate(&self, name: &str) -> Option<&[Sort]> {
        self.predicates.get(name).map(Vec::as_slice)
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
        if self.defines(&lemma.name)
            || self.symbols.contains_key(&lemma.name)
            || self.predicates.contains_key(&lemma.name)
        {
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

    /// Unfold every definition, so a statement never compares a macro against its body.
    pub fn normalize(&self, formula: &Formula) -> Result<Formula, String> {
        match formula {
            Formula::Atom(Atom::Call(name, args)) => {
                let Some(def) = self.def(name) else {
                    return Ok(Formula::Atom(Atom::Call(
                        name.clone(),
                        args.iter()
                            .map(|arg| self.normalize_term(arg))
                            .collect::<Result<_, _>>()?,
                    )));
                };
                let Body::Formula(body) = self.unfold(name, args, &def.body.clone())? else {
                    return Err(format!("{name} is a set, not a statement"));
                };
                self.normalize(&body)
            }
            Formula::Atom(atom) => Ok(Formula::Atom(self.normalize_atom(atom)?)),
            Formula::Not(inner) => Ok(Formula::Not(self.normalize(inner)?.boxed())),
            Formula::And(a, b) => Ok(Formula::And(
                self.normalize(a)?.boxed(),
                self.normalize(b)?.boxed(),
            )),
            Formula::Or(a, b) => Ok(Formula::Or(
                self.normalize(a)?.boxed(),
                self.normalize(b)?.boxed(),
            )),
            Formula::Imply(a, b) => Ok(Formula::Imply(
                self.normalize(a)?.boxed(),
                self.normalize(b)?.boxed(),
            )),
            Formula::All(bind) => Ok(Formula::All(self.normalize_bind(bind)?)),
            Formula::Some(bind) => Ok(Formula::Some(self.normalize_bind(bind)?)),
        }
    }

    fn normalize_bind(&self, bind: &Bind) -> Result<Bind, String> {
        Ok(Bind {
            var: bind.var.clone(),
            set: self.normalize_term(&bind.set)?,
            body: self.normalize(&bind.body)?.boxed(),
        })
    }

    fn normalize_atom(&self, atom: &Atom) -> Result<Atom, String> {
        Ok(match atom {
            Atom::Eq(a, b) => Atom::Eq(self.normalize_term(a)?, self.normalize_term(b)?),
            Atom::Lt(a, b) => Atom::Lt(self.normalize_term(a)?, self.normalize_term(b)?),
            Atom::In(a, b) => Atom::In(self.normalize_term(a)?, self.normalize_term(b)?),
            Atom::Call(name, args) => Atom::Call(
                name.clone(),
                args.iter()
                    .map(|arg| self.normalize_term(arg))
                    .collect::<Result<_, _>>()?,
            ),
            Atom::Falsum => Atom::Falsum,
        })
    }

    pub fn normalize_term(&self, term: &Term) -> Result<Term, String> {
        Ok(match term {
            Term::Var(name) => match self.def(name) {
                Some(def) => {
                    let Body::Term(body) = self.unfold(name, &[], &def.body.clone())? else {
                        return Err(format!("{name} is a statement, not a set"));
                    };
                    self.normalize_term(&body)?
                }
                None if self.is_symbol(name) => Term::Apply(name.clone(), Vec::new()),
                None => Term::Var(name.clone()),
            },
            Term::Call(name, args) => {
                let Some(def) = self.def(name) else {
                    if self.is_symbol(name) {
                        return Ok(Term::Apply(
                            name.clone(),
                            args.iter()
                                .map(|arg| self.normalize_term(arg))
                                .collect::<Result<_, _>>()?,
                        ));
                    }
                    return Err(format!("{name} is not a set"));
                };
                let Body::Term(body) = self.unfold(name, args, &def.body.clone())? else {
                    return Err(format!("{name} is a statement, not a set"));
                };
                self.normalize_term(&body)?
            }
            Term::Apply(name, args) => Term::Apply(
                name.clone(),
                args.iter()
                    .map(|arg| self.normalize_term(arg))
                    .collect::<Result<_, _>>()?,
            ),
            Term::Int(value) => Term::Int(*value),
            Term::Rat(value) => Term::Rat(*value),
            Term::Imag(value) => Term::Imag(*value),
            Term::Ints => Term::Ints,
            Term::Rats => Term::Rats,
            Term::Reals => Term::Reals,
            Term::Complexes => Term::Complexes,
            Term::Empty => Term::Empty,
            Term::Add(a, b) => Term::Add(
                self.normalize_term(a)?.boxed(),
                self.normalize_term(b)?.boxed(),
            ),
            Term::Sub(a, b) => Term::Sub(
                self.normalize_term(a)?.boxed(),
                self.normalize_term(b)?.boxed(),
            ),
            Term::Mul(a, b) => Term::Mul(
                self.normalize_term(a)?.boxed(),
                self.normalize_term(b)?.boxed(),
            ),
            Term::Union(a, b) => Term::Union(
                self.normalize_term(a)?.boxed(),
                self.normalize_term(b)?.boxed(),
            ),
            Term::Inter(a, b) => Term::Inter(
                self.normalize_term(a)?.boxed(),
                self.normalize_term(b)?.boxed(),
            ),
            Term::Power(inner) => Term::Power(self.normalize_term(inner)?.boxed()),
            Term::Comprehend(bind) => {
                let bind = self.normalize_bind(bind)?;
                Term::Comprehend(Box::new(bind))
            }
        })
    }
}

/// The sort of a term: `+`, `-`, `*`, `=` and `<` embed a number into the wider number, and every
/// other shape unifies what it forces.
pub fn sort_of(term: &Term, scope: &Scope, env: &Env, sorts: &mut Sorts) -> Result<Sort, String> {
    Ok(match term {
        Term::Int(_) => Sort::Int,
        Term::Rat(_) => Sort::Rat,
        Term::Imag(_) => Sort::Complex,
        Term::Var(name) => scope
            .sort(name)
            .cloned()
            .ok_or_else(|| format!("{name} is not in scope"))?,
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
                let found = sort_of(argument, scope, env, sorts)?;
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
        Term::Empty => Sort::Set(Box::new(sorts.fresh())),
        Term::Add(a, b) | Term::Mul(a, b) => {
            let a = sort_of(a, scope, env, sorts)?;
            let b = sort_of(b, scope, env, sorts)?;
            let found = sorts.embed(&a, &b)?;
            sorts.numeric(&found, false)?;
            found
        }
        Term::Sub(a, b) => {
            let a = sort_of(a, scope, env, sorts)?;
            let b = sort_of(b, scope, env, sorts)?;
            sorts.embed(&a, &b)?
        }
        Term::Union(a, b) | Term::Inter(a, b) => {
            let a = sort_of(a, scope, env, sorts)?;
            let b = sort_of(b, scope, env, sorts)?;
            sorts.unify(&a, &b)?;
            sorts.find(&a)
        }
        Term::Power(inner) => Sort::Set(Box::new(sort_of(inner, scope, env, sorts)?)),
        Term::Comprehend(bind) => {
            let set = sort_of(&bind.set, scope, env, sorts)?;
            let element = sorts.as_set(&set)?;
            let mut inner = scope.clone();
            inner.bind(bind.var.clone(), element.clone());
            well_sorted(&bind.body, &inner, env, sorts)?;
            Sort::Set(Box::new(element))
        }
    })
}

/// Whether a statement is well sorted. This is what makes the arithmetic oracle sound: it is only
/// ever asked about integers.
pub fn well_sorted(
    formula: &Formula,
    scope: &Scope,
    env: &Env,
    sorts: &mut Sorts,
) -> Result<(), String> {
    match formula {
        Formula::Atom(atom) => well_sorted_atom(atom, scope, env, sorts),
        Formula::Not(inner) => well_sorted(inner, scope, env, sorts),
        Formula::And(a, b) | Formula::Or(a, b) | Formula::Imply(a, b) => {
            well_sorted(a, scope, env, sorts)?;
            well_sorted(b, scope, env, sorts)
        }
        Formula::All(bind) | Formula::Some(bind) => {
            let set = sort_of(&bind.set, scope, env, sorts)?;
            let element = sorts.as_set(&set)?;
            let mut inner = scope.clone();
            inner.bind(bind.var.clone(), element);
            well_sorted(&bind.body, &inner, env, sorts)
        }
    }
}

fn well_sorted_atom(
    atom: &Atom,
    scope: &Scope,
    env: &Env,
    sorts: &mut Sorts,
) -> Result<(), String> {
    match atom {
        Atom::Eq(a, b) => {
            let a = sort_of(a, scope, env, sorts)?;
            let b = sort_of(b, scope, env, sorts)?;
            sorts.embed(&a, &b).map(|_| ())
        }
        Atom::Lt(a, b) => {
            let a = sort_of(a, scope, env, sorts)?;
            let b = sort_of(b, scope, env, sorts)?;
            let found = sorts.embed(&a, &b)?;
            sorts.numeric(&found, true)
        }
        Atom::In(a, b) => {
            let a = sort_of(a, scope, env, sorts)?;
            let b = sort_of(b, scope, env, sorts)?;
            let element = sorts.as_set(&b)?;
            sorts.unify(&a, &element)
        }
        Atom::Call(name, args) => {
            if let Some(signature) = env.predicate(name) {
                if signature.len() != args.len() {
                    return Err(format!(
                        "predicate {name} takes {} arguments, not {}",
                        signature.len(),
                        args.len()
                    ));
                }
                for (index, (argument, wanted)) in args.iter().zip(signature).enumerate() {
                    let found = sort_of(argument, scope, env, sorts)?;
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
                sort_of(arg, scope, env, sorts)?;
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
            Ok(())
        }
        Atom::Falsum => Ok(()),
    }
}

/// Whether a statement's terms walk the sort `Real`. Neither arithmetic oracle reads it: a real is
/// a sort for stating, not deciding, so a decision asked about a constraint on one refuses.
pub fn reads_real(
    formula: &Formula,
    scope: &Scope,
    env: &Env,
    sorts: &mut Sorts,
) -> Result<bool, String> {
    match formula {
        Formula::Atom(atom) => reads_real_atom(atom, scope, env, sorts),
        Formula::Not(inner) => reads_real(inner, scope, env, sorts),
        Formula::And(a, b) | Formula::Or(a, b) | Formula::Imply(a, b) => {
            if reads_real(a, scope, env, sorts)? {
                return Ok(true);
            }
            reads_real(b, scope, env, sorts)
        }
        Formula::All(bind) | Formula::Some(bind) => {
            let set = sort_of(&bind.set, scope, env, sorts)?;
            let element = sorts.as_set(&set)?;
            if element.has_real() {
                return Ok(true);
            }
            let mut inner = scope.clone();
            inner.bind(bind.var.clone(), element);
            reads_real(&bind.body, &inner, env, sorts)
        }
    }
}

fn reads_real_atom(
    atom: &Atom,
    scope: &Scope,
    env: &Env,
    sorts: &mut Sorts,
) -> Result<bool, String> {
    match atom {
        Atom::Eq(a, b) | Atom::Lt(a, b) | Atom::In(a, b) => {
            Ok(real_term(a, scope, env, sorts)? || real_term(b, scope, env, sorts)?)
        }
        Atom::Call(_, args) => {
            for arg in args {
                if real_term(arg, scope, env, sorts)? {
                    return Ok(true);
                }
            }
            Ok(false)
        }
        Atom::Falsum => Ok(false),
    }
}

/// Whether a term is of sort `Real`, is built from it, or holds one: the tower embeds a `Real` into
/// a `Complex`, so the sort a term ends at can hide the sort it read.
fn real_term(term: &Term, scope: &Scope, env: &Env, sorts: &mut Sorts) -> Result<bool, String> {
    let found = sort_of(term, scope, env, sorts)?;
    if sorts.find(&found).has_real() {
        return Ok(true);
    }
    match term {
        Term::Add(a, b)
        | Term::Sub(a, b)
        | Term::Mul(a, b)
        | Term::Union(a, b)
        | Term::Inter(a, b) => {
            Ok(real_term(a, scope, env, sorts)? || real_term(b, scope, env, sorts)?)
        }
        Term::Power(inner) => real_term(inner, scope, env, sorts),
        Term::Call(_, args) | Term::Apply(_, args) => {
            for arg in args {
                if real_term(arg, scope, env, sorts)? {
                    return Ok(true);
                }
            }
            Ok(false)
        }
        Term::Comprehend(bind) => {
            let set = sort_of(&bind.set, scope, env, sorts)?;
            let element = sorts.as_set(&set)?;
            if element.has_real() {
                return Ok(true);
            }
            let mut inner = scope.clone();
            inner.bind(bind.var.clone(), element);
            reads_real(&bind.body, &inner, env, sorts)
        }
        Term::Var(_)
        | Term::Int(_)
        | Term::Rat(_)
        | Term::Imag(_)
        | Term::Ints
        | Term::Rats
        | Term::Reals
        | Term::Complexes
        | Term::Empty => Ok(false),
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
