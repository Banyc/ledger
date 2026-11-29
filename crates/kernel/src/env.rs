use std::collections::BTreeMap;

use ast::{Atom, Bind, Body, Decl, Def, Formula, Lemma, Name, Param, Term};

use crate::sort::{Scope, Sort, Sorts};
use crate::subst::{Fresh, substitute, substitute_term};

/// A lemma's statement, without its proof: what a citation is checked against.
#[derive(Clone)]
pub struct Signature {
    pub params: Vec<Param>,
    pub given: Vec<Formula>,
    pub prove: Formula,
}

/// Every declaration read so far. A definition is a macro, so nothing here is an assumption.
#[derive(Default)]
pub struct Env {
    defs: BTreeMap<Name, Def>,
    lemmas: BTreeMap<Name, Signature>,
}

impl Env {
    pub fn declare(&mut self, declaration: &Decl) -> Result<(), String> {
        match declaration {
            Decl::Def(def) => {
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
                let mut resolved = def.clone();
                resolved.body = match &def.body {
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
                };
                self.defs.insert(def.name.clone(), resolved);
                Ok(())
            }
            Decl::Lemma(lemma) => {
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
        }
    }

    pub fn defines(&self, name: &str) -> bool {
        self.defs.contains_key(name)
    }

    pub fn lemma(&self, name: &str) -> Option<&Signature> {
        self.lemmas.get(name)
    }

    /// A definition's body with its parameters replaced by the arguments given.
    fn unfold(&self, name: &str, args: &[Term], body: &Body) -> Result<Body, String> {
        let Some(def) = self.defs.get(name) else {
            return Err(format!("{name} is not defined"));
        };
        if def.params.len() != args.len() {
            return Err(format!(
                "def {name} takes {} arguments, not {}",
                def.params.len(),
                args.len()
            ));
        }
        let mut fresh = Fresh::default();
        let mut taken = body.clone();
        for (param, arg) in def.params.iter().zip(args) {
            let Param::Value(variable) = param else {
                return Err(format!("def {name}: a macro takes values only"));
            };
            taken = match taken {
                Body::Formula(formula) => {
                    Body::Formula(substitute(&formula, variable, arg, &mut fresh))
                }
                Body::Term(term) => Body::Term(substitute_term(&term, variable, arg, &mut fresh)),
            };
        }
        Ok(taken)
    }

    /// Unfold every definition, so a statement never compares a macro against its body.
    pub fn normalize(&self, formula: &Formula) -> Result<Formula, String> {
        match formula {
            Formula::Atom(Atom::Call(name, args)) => {
                let Some(def) = self.defs.get(name) else {
                    return Ok(formula.clone());
                };
                let Body::Formula(body) = self.unfold(name, args, &def.body.clone())? else {
                    return Err(format!("{name} is a set, not a statement"));
                };
                self.normalize(&body)
            }
            Formula::Atom(Atom::In(_, set)) if *set == Term::Empty => Ok(Formula::falsum()),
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
            Term::Var(name) => match self.defs.get(name) {
                Some(def) => {
                    let Body::Term(body) = self.unfold(name, &[], &def.body.clone())? else {
                        return Err(format!("{name} is a statement, not a set"));
                    };
                    self.normalize_term(&body)?
                }
                None => Term::Var(name.clone()),
            },
            Term::Call(name, args) => {
                let Some(def) = self.defs.get(name) else {
                    return Err(format!("{name} is not a set"));
                };
                let Body::Term(body) = self.unfold(name, args, &def.body.clone())? else {
                    return Err(format!("{name} is a statement, not a set"));
                };
                self.normalize_term(&body)?
            }
            Term::Int(value) => Term::Int(*value),
            Term::Ints => Term::Ints,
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

/// The sort of a term, unifying what the term's shape forces.
pub fn sort_of(term: &Term, scope: &Scope, env: &Env, sorts: &mut Sorts) -> Result<Sort, String> {
    Ok(match term {
        Term::Int(_) => Sort::Int,
        Term::Var(name) => scope
            .sort(name)
            .cloned()
            .ok_or_else(|| format!("{name} is not in scope"))?,
        Term::Call(name, _) => return Err(format!("{name} is not unfolded")),
        Term::Ints => Sort::Set(Box::new(Sort::Int)),
        Term::Empty => Sort::Set(Box::new(sorts.fresh())),
        Term::Add(a, b) => {
            let a = sort_of(a, scope, env, sorts)?;
            let b = sort_of(b, scope, env, sorts)?;
            sorts.unify(&a, &Sort::Int)?;
            sorts.unify(&b, &Sort::Int)?;
            Sort::Int
        }
        Term::Sub(a, b) => {
            let a = sort_of(a, scope, env, sorts)?;
            let b = sort_of(b, scope, env, sorts)?;
            sorts.unify(&a, &b)?;
            sorts.find(&a)
        }
        Term::Mul(a, b) => {
            let a = sort_of(a, scope, env, sorts)?;
            let b = sort_of(b, scope, env, sorts)?;
            sorts.unify(&a, &Sort::Int)?;
            sorts.unify(&b, &Sort::Int)?;
            Sort::Int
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
            sorts.unify(&a, &b)
        }
        Atom::Lt(a, b) => {
            let a = sort_of(a, scope, env, sorts)?;
            let b = sort_of(b, scope, env, sorts)?;
            sorts.unify(&a, &Sort::Int)?;
            sorts.unify(&b, &Sort::Int)
        }
        Atom::In(a, b) => {
            let a = sort_of(a, scope, env, sorts)?;
            let b = sort_of(b, scope, env, sorts)?;
            let element = sorts.as_set(&b)?;
            sorts.unify(&a, &element)
        }
        Atom::Call(name, args) => {
            for arg in args {
                sort_of(arg, scope, env, sorts)?;
            }
            if env.defs.contains_key(name) {
                return Err(format!("{name} is a macro and was not unfolded"));
            }
            Ok(())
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

/// `t` with `name` replaced, keeping the term's own shape.
pub fn rename_term(term: &Term, name: &str, to: &Term, fresh: &mut Fresh) -> Term {
    substitute_term(term, name, to, fresh)
}
