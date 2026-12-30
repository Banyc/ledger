//! Definitions by recursion: the equations a `def` with a `match` states, the check that every
//! recursive call is on a field or below the declaration's measure, and the rewrite they are.

use ast::decl::{Nest, Pattern};
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use ast::{
    Arm, Atom, Bind, Body, Clauses, Decreasing, FBind, FoldBind, Formula, FormulaLet, Function,
    MatchArm, Name, Param, SortName, TBind, Term, TermLet,
};

use crate::datatype::Datatypes;
use crate::env::{sort_of_name, sort_of_name_with};
use crate::sort::Sort;
use crate::subst::{
    Fresh, Holes, Instantiation, canonical_formula, free_vars, instantiate, instantiate_term,
    substitute as substitute_formula,
};

/// One parameter of a definition: a value at the sort it declares, or a relation of the arity it
/// writes, which only a defined predicate takes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Formal {
    Value(Sort),
    Predicate(usize),
}

/// The sorts a definition takes and returns; a `None` result is a defined predicate.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Signature {
    pub arguments: Vec<Formal>,
    pub result: Option<Sort>,
    pub parameters: Vec<Name>,
    /// The name of each value argument, substituted into the result sort at an application.
    pub names: Vec<Option<Name>>,
}

/// Replace each sort parameter in `sort` by the sort its application bound.
pub fn substitute_sort(sort: &Sort, bound: &BTreeMap<Name, Sort>, parameters: &[Name]) -> Sort {
    match sort {
        Sort::Opaque(name) if parameters.contains(name) => {
            bound.get(name).cloned().unwrap_or_else(|| sort.clone())
        }
        Sort::Seq(inner) => Sort::Seq(Box::new(substitute_sort(inner, bound, parameters))),
        Sort::Set(inner) => Sort::Set(Box::new(substitute_sort(inner, bound, parameters))),
        Sort::Product(left, right) => Sort::Product(
            Box::new(substitute_sort(left, bound, parameters)),
            Box::new(substitute_sort(right, bound, parameters)),
        ),
        Sort::Applied(name, arguments) => Sort::Applied(
            name.clone(),
            arguments
                .iter()
                .map(|argument| substitute_sort(argument, bound, parameters))
                .collect(),
        ),
        Sort::Indexed(name, arguments, terms) => Sort::Indexed(
            name.clone(),
            arguments
                .iter()
                .map(|argument| substitute_sort(argument, bound, parameters))
                .collect(),
            terms.clone(),
        ),
        other => other.clone(),
    }
}

/// Replace each index variable in `sort` by the term its application bound.
pub fn substitute_sort_terms(sort: &Sort, bound: &BTreeMap<Name, Term>) -> Sort {
    match sort {
        Sort::Applied(name, arguments) => Sort::Applied(
            name.clone(),
            arguments
                .iter()
                .map(|argument| substitute_sort_terms(argument, bound))
                .collect(),
        ),
        Sort::Indexed(name, arguments, terms) => Sort::Indexed(
            name.clone(),
            arguments
                .iter()
                .map(|argument| substitute_sort_terms(argument, bound))
                .collect(),
            terms
                .iter()
                .map(|term| substitute_index_terms(term, bound))
                .collect(),
        ),
        Sort::Seq(inner) => Sort::Seq(Box::new(substitute_sort_terms(inner, bound))),
        Sort::Set(inner) => Sort::Set(Box::new(substitute_sort_terms(inner, bound))),
        Sort::Product(left, right) => Sort::Product(
            Box::new(substitute_sort_terms(left, bound)),
            Box::new(substitute_sort_terms(right, bound)),
        ),
        other => other.clone(),
    }
}

fn substitute_index_terms(term: &Term, bound: &BTreeMap<Name, Term>) -> Term {
    match term {
        Term::Var(name) => bound.get(name).cloned().unwrap_or_else(|| term.clone()),
        Term::Call(name, args) => Term::Call(
            name.clone(),
            args.iter()
                .map(|argument| substitute_index_terms(argument, bound))
                .collect(),
        ),
        Term::Apply(name, args) => Term::Apply(
            name.clone(),
            args.iter()
                .map(|argument| substitute_index_terms(argument, bound))
                .collect(),
        ),
        Term::Add(a, b) => Term::Add(
            Box::new(substitute_index_terms(a, bound)),
            Box::new(substitute_index_terms(b, bound)),
        ),
        Term::Sub(a, b) => Term::Sub(
            Box::new(substitute_index_terms(a, bound)),
            Box::new(substitute_index_terms(b, bound)),
        ),
        Term::Mul(a, b) => Term::Mul(
            Box::new(substitute_index_terms(a, bound)),
            Box::new(substitute_index_terms(b, bound)),
        ),
        other => other.clone(),
    }
}

fn contains_unbound(formal: &Sort, parameters: &[Name], bound: &BTreeMap<Name, Sort>) -> bool {
    match formal {
        Sort::Opaque(name) => parameters.contains(name) && !bound.contains_key(name),
        Sort::Seq(inner) | Sort::Set(inner) => contains_unbound(inner, parameters, bound),
        Sort::Product(left, right) => {
            contains_unbound(left, parameters, bound) || contains_unbound(right, parameters, bound)
        }
        Sort::Applied(_, arguments) | Sort::Indexed(_, arguments, _) => arguments
            .iter()
            .any(|argument| contains_unbound(argument, parameters, bound)),
        _ => false,
    }
}

fn freshen(
    formal: &Sort,
    parameters: &[Name],
    bound: &mut BTreeMap<Name, Sort>,
    sorts: &mut crate::sort::Sorts,
) -> Sort {
    match formal {
        Sort::Opaque(name) if parameters.contains(name) => bound
            .entry(name.clone())
            .or_insert_with(|| sorts.fresh())
            .clone(),
        Sort::Seq(inner) => Sort::Seq(Box::new(freshen(inner, parameters, bound, sorts))),
        Sort::Set(inner) => Sort::Set(Box::new(freshen(inner, parameters, bound, sorts))),
        Sort::Product(left, right) => Sort::Product(
            Box::new(freshen(left, parameters, bound, sorts)),
            Box::new(freshen(right, parameters, bound, sorts)),
        ),
        Sort::Applied(name, arguments) => Sort::Applied(
            name.clone(),
            arguments
                .iter()
                .map(|argument| freshen(argument, parameters, bound, sorts))
                .collect(),
        ),
        Sort::Indexed(name, arguments, terms) => Sort::Indexed(
            name.clone(),
            arguments
                .iter()
                .map(|argument| freshen(argument, parameters, bound, sorts))
                .collect(),
            terms.clone(),
        ),
        other => other.clone(),
    }
}

/// Match a definition's formal argument sort against the sort an application supplies, binding the
/// signature's sort parameters and unifying every concrete part — a formal whose parameter is fixed
/// reads back at that sort, not at the name the declaration writes.
pub fn match_formal(
    formal: &Sort,
    found: &Sort,
    parameters: &[Name],
    bound: &mut BTreeMap<Name, Sort>,
    sorts: &mut crate::sort::Sorts,
) -> Result<(), String> {
    let found = sorts.find(found);
    if matches!(found, Sort::Var(_)) && contains_unbound(formal, parameters, bound) {
        let fresh = freshen(formal, parameters, bound, sorts);
        return sorts.unify(&fresh, &found);
    }
    match formal {
        Sort::Opaque(name) if parameters.contains(name) => match bound.get(name).cloned() {
            Some(held) => unify_or_embed(&held, &found, sorts),
            None => {
                bound.insert(name.clone(), found);
                Ok(())
            }
        },
        Sort::Seq(inner) => match found {
            Sort::Seq(actual) => match_formal(inner, &actual, parameters, bound, sorts),
            other => sorts.unify(&substitute_sort(formal, bound, parameters), &other),
        },
        Sort::Set(inner) => match found {
            Sort::Set(actual) => match_formal(inner, &actual, parameters, bound, sorts),
            other => sorts.unify(&substitute_sort(formal, bound, parameters), &other),
        },
        Sort::Product(left, right) => match found {
            Sort::Product(a, b) => {
                match_formal(left, &a, parameters, bound, sorts)?;
                match_formal(right, &b, parameters, bound, sorts)
            }
            other => sorts.unify(&substitute_sort(formal, bound, parameters), &other),
        },
        Sort::Applied(left_name, formal_args) => match found {
            Sort::Applied(right_name, actual_args)
                if *left_name == right_name && formal_args.len() == actual_args.len() =>
            {
                for (formal_arg, actual_arg) in formal_args.iter().zip(&actual_args) {
                    match_formal(formal_arg, actual_arg, parameters, bound, sorts)?;
                }
                Ok(())
            }
            other => sorts.unify(&substitute_sort(formal, bound, parameters), &other),
        },
        Sort::Indexed(left_name, formal_args, formal_terms) => match found {
            Sort::Indexed(right_name, actual_args, actual_terms)
                if *left_name == right_name
                    && formal_args.len() == actual_args.len()
                    && formal_terms.len() == actual_terms.len() =>
            {
                for (formal_arg, actual_arg) in formal_args.iter().zip(&actual_args) {
                    match_formal(formal_arg, actual_arg, parameters, bound, sorts)?;
                }
                for (formal_term, actual_term) in formal_terms.iter().zip(&actual_terms) {
                    if let Term::Var(name) = formal_term
                        && !sorts.is_meta(name)
                    {
                        continue;
                    }
                    let formal_term = sorts.resolve_term(formal_term);
                    let actual_term = sorts.resolve_term(actual_term);
                    sorts.unify_term(&formal_term, &actual_term)?;
                }
                Ok(())
            }
            other => sorts.unify(&substitute_sort(formal, bound, parameters), &other),
        },
        other => unify_or_embed(other, &found, sorts),
    }
}

/// A written sort with value index variables replaced by the terms a relation application supplies
/// for its earlier columns: `Vec(A, n)` at `n := Nat_zero` is `Vec(A, Nat_zero)`.
pub fn written_sort_with(
    sort: &SortName,
    bindings: &BTreeMap<Name, Term>,
) -> Result<SortName, String> {
    Ok(match sort {
        SortName::Seq(inner) => SortName::Seq(Box::new(written_sort_with(inner, bindings)?)),
        SortName::Set(inner) => SortName::Set(Box::new(written_sort_with(inner, bindings)?)),
        SortName::Product(left, right) => SortName::Product(
            Box::new(written_sort_with(left, bindings)?),
            Box::new(written_sort_with(right, bindings)?),
        ),
        SortName::Applied(name, arguments) => SortName::Applied(
            name.clone(),
            arguments
                .iter()
                .map(|argument| written_sort_with(argument, bindings))
                .collect::<Result<_, _>>()?,
        ),
        SortName::Indexed(name, arguments, terms) => SortName::Indexed(
            name.clone(),
            arguments
                .iter()
                .map(|argument| written_sort_with(argument, bindings))
                .collect::<Result<_, _>>()?,
            terms
                .iter()
                .map(|term| crate::datatype::substitute_index(term, bindings))
                .collect::<Result<_, _>>()?,
        ),
        other => other.clone(),
    })
}

/// Bind the sort parameters an indexed family's sort arguments mention: one names its own scheme
/// parameter when no column carried a concrete sort for it, so an application at `Vec(A, n)` is an
/// application at the declaration's own `A`.
fn bind_written_parameters(sort: &SortName, parameters: &[Name], bound: &mut BTreeMap<Name, Sort>) {
    match sort {
        SortName::Opaque(name) if parameters.contains(name) => {
            bound
                .entry(name.clone())
                .or_insert_with(|| Sort::Opaque(name.clone()));
        }
        SortName::Seq(inner) | SortName::Set(inner) => {
            bind_written_parameters(inner, parameters, bound);
        }
        SortName::Product(left, right) => {
            bind_written_parameters(left, parameters, bound);
            bind_written_parameters(right, parameters, bound);
        }
        SortName::Applied(_, arguments) => {
            for argument in arguments {
                bind_written_parameters(argument, parameters, bound);
            }
        }
        SortName::Indexed(_, arguments, _) => {
            for argument in arguments {
                bind_written_parameters(argument, parameters, bound);
            }
        }
        _ => {}
    }
}

/// Match a written sort name against the sort a term supplies, binding sort parameters and
/// comparing an indexed family's index terms structurally: unlike `match_formal`, the written form
/// still carries `Vec(A, n)`'s sort arguments, so it binds `A` and checks the index.
pub fn match_written(
    formal: &SortName,
    found: &Sort,
    datatypes: &Datatypes,
    parameters: &[Name],
    bound: &mut BTreeMap<Name, Sort>,
    sorts: &mut crate::sort::Sorts,
) -> Result<(), String> {
    if let SortName::Indexed(name, arguments, terms) = formal {
        bind_written_parameters(formal, parameters, bound);
        let found = sorts.find(found);
        if matches!(found, Sort::Var(_)) {
            return sorts.unify(&found, &sort_of_name_with(formal, Some(datatypes)));
        }
        return match found {
            Sort::Indexed(got, actual_args, indices)
                if got == *name
                    && actual_args.len() == arguments.len()
                    && indices.len() == terms.len() =>
            {
                for (written, actual) in arguments.iter().zip(&actual_args) {
                    let formal = sort_of_name_with(written, Some(datatypes));
                    match_formal(&formal, actual, parameters, bound, sorts)?;
                }
                for (written, actual) in terms.iter().zip(&indices) {
                    let written = sorts.refine_index(written);
                    let actual = sorts.refine_index(actual);
                    sorts.unify_term(&written, &actual)?;
                }
                Ok(())
            }
            other => Err(format!(
                "{} is not {}{}",
                other,
                name,
                if terms.is_empty() {
                    String::new()
                } else {
                    format!(
                        "[{}]",
                        terms
                            .iter()
                            .map(ToString::to_string)
                            .collect::<Vec<_>>()
                            .join(", ")
                    )
                }
            )),
        };
    }
    match_formal(
        &sort_of_name_with(formal, Some(datatypes)),
        found,
        parameters,
        bound,
        sorts,
    )
}

fn unify_or_embed(left: &Sort, right: &Sort, sorts: &mut crate::sort::Sorts) -> Result<(), String> {
    let left = sorts.find(left);
    let right = sorts.find(right);
    if left.is_number() && right.is_number() {
        sorts.embed(&left, &right).map(|_| ())
    } else {
        sorts.unify(&left, &right)
    }
}

/// The shape a definition has when a recursion may descend on its value: `decreasing Size(t)`, one
/// parameter at a declared sort into the integers whose every arm is a nonnegative sum of its calls.
#[derive(Clone, Debug)]
pub struct SizeShape {
    pub name: Name,
    pub sort: Sort,
    pub parameter: Name,
    pub clauses: Clauses,
    pub arms: Vec<Arm>,
}

/// Every definition by structural recursion a replay accepted, keyed by the name it was written at.
#[derive(Default)]
pub struct Functions {
    registered: BTreeMap<Name, Registered>,
    /// The datatypes in scope when a definition registered, for nested pattern sub-sorts.
    datatypes: Datatypes,
    /// Whether a measure's equations are left unwritten, as the written-form pass reads them.
    stable: bool,
}

struct Registered {
    signature: Signature,
    params: Vec<Param>,
    matched: usize,
    clauses: Clauses,
    arms: Vec<(usize, Arm)>,
    measured: bool,
}

impl Functions {
    /// Whether the name is a definition by structural recursion.
    pub fn contains(&self, name: &str) -> bool {
        self.registered.contains_key(name)
    }

    /// Leave every measure's equations unwritten from here on: the statement text is the written form.
    pub fn stable(&mut self) {
        self.stable = true;
    }

    /// Whether measure equations are left unwritten, as the emitter's written-form pass reads them.
    pub fn is_stable(&self) -> bool {
        self.stable
    }

    /// The definitions whose declaration states a measure: Lean reads their equations as theorems,
    /// not as definitional equalities, so an emitted step re-normalises with the theorem's name.
    pub fn measured(&self) -> Vec<Name> {
        self.registered
            .iter()
            .filter(|(_, held)| held.measured)
            .map(|(name, _)| name.clone())
            .collect()
    }

    /// The definitions whose declaration states a measure on the integer, whose equations are the
    /// integer's two clauses: those emit one theorem per clause, the others the definition's own name.
    pub fn measured_on_integer(&self) -> Vec<Name> {
        self.registered
            .iter()
            .filter(|(_, held)| held.measured && held.clauses.integer())
            .map(|(name, _)| name.clone())
            .collect()
    }

    /// The signature a definition was declared with, and `None` for a name that is not one.
    pub fn signature(&self, name: &str) -> Option<&Signature> {
        self.registered.get(name).map(|held| &held.signature)
    }

    /// The shape a name has when a recursion may descend on its value, `None` for a name that is no
    /// such definition, and the refusal for one whose arms are no size: every arm's body is a `Z`
    /// expression over its own recursive calls whose nonnegativity follows from its equations.
    pub fn size_shape(&self, name: &str) -> Option<Result<SizeShape, String>> {
        let registered = self.registered.get(name)?;
        let [Formal::Value(sort)] = registered.signature.arguments.as_slice() else {
            return None;
        };
        if registered.signature.result.as_ref() != Some(&Sort::Int) {
            return None;
        }
        let Clauses::Declared(_) = &registered.clauses else {
            return None;
        };
        for (constructor, arm) in &registered.arms {
            let Body::Term(body) = &arm.body else {
                return Some(Err(format!(
                    "{name} is defined by a statement, and a measure into a declared sort is a \
                     definition of a value that decreases"
                )));
            };
            if let Err(missing) = size_arm(&registered.clauses, name, *constructor, arm, body) {
                return Some(Err(format!(
                    "{name}'s arm `{}` states `{body}`, and a measure the kernel unfolds is a size \
                     its own equations make nonnegative: \
                     {missing}",
                    registered.clauses.clause(*constructor).name
                )));
            }
        }
        let arms = registered.arms.iter().map(|(_, arm)| arm.clone()).collect();
        Some(Ok(SizeShape {
            name: name.to_owned(),
            sort: sort.clone(),
            parameter: registered.params[0].name().to_owned(),
            clauses: registered.clauses.clone(),
            arms,
        }))
    }

    /// Record one definition and the equations its arms state, refusing one whose recursive call is
    /// not on a field of the matched value: that is what makes it total, and a call on anything else
    /// is a recursion with no measure to decrease.
    pub fn declare(
        &mut self,
        function: &Function,
        datatypes: &Datatypes,
        parameters: &[Name],
    ) -> Result<(), String> {
        self.declare_with(function, datatypes, parameters, &BTreeMap::new())
    }

    /// Record one definition beside the other definitions of its mutual block, so a call to a peer
    /// is checked as a recursive call and descends a field of the matched clause.
    pub fn declare_with(
        &mut self,
        function: &Function,
        datatypes: &Datatypes,
        parameters: &[Name],
        peers: &BTreeMap<Name, Function>,
    ) -> Result<(), String> {
        let name = function.name.as_str();
        for param in &function.params {
            match param {
                Param::Value { name, sort: None } => {
                    return Err(format!(
                        "{name} has no sort, and a definition's parameter declares the sort it takes"
                    ));
                }
                Param::Predicate { .. } => {}
                _ => {}
            }
        }
        let Some(matched) = function.matched_position() else {
            return Err(format!(
                "{} matches on {}, and a definition matches on one of its parameters",
                name, function.matched
            ));
        };
        let Param::Value {
            sort: Some(sort), ..
        } = &function.params[matched]
        else {
            return Err(format!(
                "{name} matches on {}, whose sort is no declared inductive sort",
                function.matched
            ));
        };
        let Some(clauses) = datatypes.clauses(sort) else {
            return Err(format!(
                "{name} matches on {}, whose sort {sort} is no declared inductive sort",
                function.matched
            ));
        };
        self.datatypes = datatypes.clone();
        let shapes: Vec<crate::env::pattern::ArmShape> = function
            .arms
            .iter()
            .map(|arm| crate::env::pattern::ArmShape {
                constructor: &arm.constructor,
                fields: &arm.patterns,
            })
            .collect();
        crate::env::pattern::check_arms(datatypes, &clauses, &shapes).map_err(|error| match error {
            crate::env::pattern::ArmError::Refused(reason) => reason,
            crate::env::pattern::ArmError::Missing {
                witness,
                flat,
                arms,
            } => {
                if flat {
                    format!(
                        "{name} matches on {} and writes {arms} arm(s), and the declaration has {} clause(s)",
                        clauses.name(),
                        clauses.count()
                    )
                } else {
                    format!(
                        "match on {} leaves a case uncovered: {witness}",
                        clauses.name()
                    )
                }
            }
        })?;
        let mut arms: Vec<(usize, Arm)> = Vec::with_capacity(function.arms.len());
        for arm in &function.arms {
            let constructor = clauses
                .position(&arm.constructor)
                .expect("the arm set was validated");
            check_arm(function, &clauses, constructor, arm, self, datatypes, peers)?;
            arms.push((constructor, arm.clone()));
        }
        let mut arguments = Vec::with_capacity(function.params.len());
        let mut params = Vec::with_capacity(function.params.len());
        let mut names = Vec::with_capacity(function.params.len());
        for param in &function.params {
            arguments.push(match param {
                Param::Value {
                    sort: Some(sort), ..
                } => Formal::Value(sort_of_name_with(sort, Some(datatypes))),
                Param::Predicate { arity, .. } => Formal::Predicate(*arity),
                Param::Value { sort: None, .. } => {
                    unreachable!("every parameter's sort is read above")
                }
            });
            names.push(match param {
                Param::Value { name, .. } => Some(name.clone()),
                Param::Predicate { .. } => None,
            });
            params.push(param.clone());
        }
        self.registered.insert(
            function.name.clone(),
            Registered {
                signature: Signature {
                    arguments,
                    result: function
                        .result
                        .as_ref()
                        .map(|sort| sort_of_name_with(sort, Some(datatypes))),
                    parameters: parameters.to_vec(),
                    names,
                },
                params,
                matched,
                clauses,
                arms,
                measured: function.decreasing.is_some(),
            },
        );
        Ok(())
    }

    /// Forget a definition, for the one an arm's sort then refused: nothing a later declaration reads
    /// may see it.
    pub fn forget(&mut self, name: &str) {
        self.registered.remove(name);
    }

    /// Whether the name is a definition whose arms are statements.
    pub fn is_predicate(&self, name: &str) -> bool {
        self.registered
            .get(name)
            .is_some_and(|held| held.signature.result.is_none())
    }

    /// The term with every application of a definition rewritten by its equations: the matched
    /// argument's clause picks the arm — when `premises` decide the guard it carries — and the
    /// parameters and binders take the call's arguments and the clause's fields.
    pub fn rewrite(&self, term: &Term, premises: &[Formula]) -> Result<Term, String> {
        rebuild(term, &mut |held| self.step(held, premises))
    }

    /// The statement with every application of a defined predicate rewritten by its equations, the
    /// same walk the term rewrite is: an arm's statement is the one the application reduces to.
    pub fn rewrite_formula(
        &self,
        formula: &Formula,
        premises: &[Formula],
    ) -> Result<Formula, String> {
        Ok(match formula {
            Formula::Atom(Atom::Call(name, args)) if self.is_predicate(name) => {
                let args = args
                    .iter()
                    .map(|arg| self.rewrite(arg, premises))
                    .collect::<Result<Vec<_>, _>>()?;
                self.step_predicate(name, &args, premises)?
            }
            Formula::Atom(atom) => Formula::Atom(self.rewrite_atom(atom, premises)?),
            Formula::Not(inner) => Formula::Not(self.rewrite_formula(inner, premises)?.boxed()),
            Formula::And(a, b) => Formula::And(
                self.rewrite_formula(a, premises)?.boxed(),
                self.rewrite_formula(b, premises)?.boxed(),
            ),
            Formula::Or(a, b) => Formula::Or(
                self.rewrite_formula(a, premises)?.boxed(),
                self.rewrite_formula(b, premises)?.boxed(),
            ),
            Formula::Imply(a, b) => Formula::Imply(
                self.rewrite_formula(a, premises)?.boxed(),
                self.rewrite_formula(b, premises)?.boxed(),
            ),
            Formula::All(bind) => Formula::All(Bind {
                var: bind.var.clone(),
                set: self.rewrite(&bind.set, premises)?,
                body: self
                    .rewrite_formula(&bind.body, &scoped(premises, &bind.var))?
                    .boxed(),
            }),
            Formula::Some(bind) => Formula::Some(Bind {
                var: bind.var.clone(),
                set: self.rewrite(&bind.set, premises)?,
                body: self
                    .rewrite_formula(&bind.body, &scoped(premises, &bind.var))?
                    .boxed(),
            }),
            Formula::Let(bind) => {
                let mut narrowed = premises.to_vec();
                for binder in bind.pattern.binders() {
                    narrowed = scoped(&narrowed, &binder).to_vec();
                }
                Formula::Let(Box::new(FormulaLet {
                    pattern: bind.pattern.clone(),
                    value: self.rewrite(&bind.value, premises)?.boxed(),
                    body: self.rewrite_formula(&bind.body, &narrowed)?.boxed(),
                }))
            }
        })
    }

    fn rewrite_atom(&self, atom: &Atom, premises: &[Formula]) -> Result<Atom, String> {
        Ok(match atom {
            Atom::Eq(a, b) => Atom::Eq(self.rewrite(a, premises)?, self.rewrite(b, premises)?),
            Atom::Lt(a, b) => Atom::Lt(self.rewrite(a, premises)?, self.rewrite(b, premises)?),
            Atom::In(a, b) => Atom::In(self.rewrite(a, premises)?, self.rewrite(b, premises)?),
            Atom::Call(name, args) => Atom::Call(
                name.clone(),
                args.iter()
                    .map(|arg| self.rewrite(arg, premises))
                    .collect::<Result<Vec<_>, _>>()?,
            ),
            Atom::Falsum => Atom::Falsum,
        })
    }

    fn step(&self, held: &Term, premises: &[Formula]) -> Result<Term, String> {
        let Term::Call(name, args) = held else {
            return Ok(held.clone());
        };
        let Some(registered) = self.registered.get(name) else {
            return Ok(held.clone());
        };
        if self.stable && registered.measured {
            return Ok(held.clone());
        }
        if args.len() != registered.signature.arguments.len() {
            return Err(format!(
                "{name} takes {} argument(s), and this application supplies {}",
                registered.signature.arguments.len(),
                args.len()
            ));
        }
        if registered.signature.result.is_none() {
            return Err(format!(
                "{name} is a defined predicate, and its application is a statement, not a set"
            ));
        }
        let Some((arm, fields)) =
            registered.matching(&self.datatypes, &args[registered.matched], premises)
        else {
            return Ok(held.clone());
        };
        let mut formals: Vec<(&str, &Term)> = Vec::with_capacity(registered.params.len());
        for (param, argument) in registered.params.iter().zip(args) {
            formals.push((param.name(), argument));
        }
        for (binder, field) in arm.binders.iter().zip(&fields) {
            formals.push((binder.as_str(), field));
        }
        let Body::Term(body) = arm.body.clone() else {
            return Err(format!(
                "{name} is a defined predicate, and its application is a statement, not a set"
            ));
        };
        let body = instantiate_term(&body, &formals, &mut Fresh::default())?;
        self.rewrite(&body, premises)
    }

    /// The statement an application of a defined predicate rewrites to, by its equations.
    fn step_predicate(
        &self,
        name: &str,
        args: &[Term],
        premises: &[Formula],
    ) -> Result<Formula, String> {
        let Some(registered) = self.registered.get(name) else {
            return Err(format!("{name} is not a definition"));
        };
        if self.stable && registered.measured {
            return Ok(Formula::Atom(Atom::Call(name.to_owned(), args.to_vec())));
        }
        let Some((arm, fields)) =
            registered.matching(&self.datatypes, &args[registered.matched], premises)
        else {
            return Ok(Formula::Atom(Atom::Call(name.to_owned(), args.to_vec())));
        };
        let (names, instantiations) = registered.instantiations(args, arm, &fields)?;
        let Body::Formula(body) = arm.body.clone() else {
            return Err(format!(
                "{name} is a definition of a value, and its application is a term, not a statement"
            ));
        };
        let formals: Vec<(&str, Instantiation)> = names
            .iter()
            .map(String::as_str)
            .zip(instantiations)
            .collect();
        let body = instantiate(&body, &formals, &mut Fresh::default())?;
        self.rewrite_formula(&body, premises)
    }
}

impl Registered {
    /// The formal names and what each is replaced by: the application's argument for a value
    /// parameter, and the relation the argument names for a predicate one, applied to one hole per
    /// argument the parameter takes.
    fn instantiations(
        &self,
        args: &[Term],
        arm: &Arm,
        fields: &[Term],
    ) -> Result<(Vec<Name>, Vec<Instantiation>), String> {
        let mut names = Vec::with_capacity(self.params.len() + arm.binders.len());
        let mut instantiations = Vec::with_capacity(self.params.len() + arm.binders.len());
        let mut fresh = Fresh::default();
        for (param, argument) in self.params.iter().zip(args) {
            names.push(param.name().to_owned());
            instantiations.push(match param {
                Param::Value { .. } => Instantiation::Value(argument.clone()),
                Param::Predicate { arity, .. } => {
                    let Term::Var(relation) = argument else {
                        return Err(format!(
                            "{} takes a relation, and `{argument}` is no relation's name",
                            param.name()
                        ));
                    };
                    let holes: Vec<Name> = (0..*arity).map(|_| fresh.next("hole")).collect();
                    Instantiation::Predicate {
                        holes: Some(Holes {
                            holes: holes.clone(),
                            fixed: BTreeSet::new(),
                        }),
                        body: Formula::Atom(Atom::Call(
                            relation.clone(),
                            holes.into_iter().map(Term::Var).collect(),
                        )),
                    }
                }
            });
        }
        for (binder, field) in arm.binders.iter().zip(fields) {
            names.push(binder.clone());
            instantiations.push(Instantiation::Value(field.clone()));
        }
        Ok((names, instantiations))
    }

    /// The arm the argument picks and its fields, or `None` when its guard is undecided.
    fn matching<'a>(
        &'a self,
        datatypes: &Datatypes,
        argument: &Term,
        premises: &[Formula],
    ) -> Option<(&'a Arm, Vec<Term>)> {
        let Some((constructor, fields)) = self.clauses.of_term(argument) else {
            // No clause builds this argument, so the clause is the one its guard decides.
            return self.decided(argument, premises);
        };
        let guards = self.clauses.guard(constructor, argument, &fields);
        if !guards.iter().all(|guard| holds(premises, guard)) {
            return self.decided(argument, premises);
        }
        for (index, arm) in &self.arms {
            if *index != constructor {
                continue;
            }
            let (matched, leaf_values) = crate::env::pattern::match_arm_values(
                datatypes,
                &self.clauses,
                &arm.constructor,
                &arm.patterns,
                &fields,
            );
            match matched {
                crate::env::pattern::Matched::No => continue,
                crate::env::pattern::Matched::Unknown => return None,
                crate::env::pattern::Matched::Yes => return Some((arm, leaf_values)),
            }
        }
        None
    }

    /// The clause the premises decide, for an argument no clause of the sort builds: the integer's
    /// `nonpos` arm, whose field is empty, so `F(a, k)` is its term wherever the premises put `k` at
    /// most zero. The `succ` arm is read only at a successor the argument writes, `t + 1`.
    fn decided<'a>(
        &'a self,
        argument: &Term,
        premises: &[Formula],
    ) -> Option<(&'a Arm, Vec<Term>)> {
        if !self.clauses.integer() {
            return None;
        }
        let guards = self.clauses.guard(0, argument, &[]);
        if !guards.iter().all(|guard| holds(premises, guard)) {
            return None;
        }
        let (_, arm) = self.arms.iter().find(|(index, _)| *index == 0)?;
        Some((arm, Vec::new()))
    }
}

/// The premises a binder leaves in force: one that names the bound variable is about another
/// variable, so a clause guard inside the binder is not decided by it.
pub(crate) fn scoped(premises: &[Formula], variable: &str) -> Rc<Vec<Formula>> {
    if let Some(held) = memo::scoped(premises, variable) {
        return held;
    }
    let held: Vec<Formula> = premises
        .iter()
        .filter(|premise| !free_vars(premise).contains(variable))
        .cloned()
        .collect();
    memo::keep_scoped(premises, variable, &held);
    Rc::new(held)
}

/// Whether the kernel can prove the statement from the premises it holds: `ring` decides a mixture of
/// equalities and cuts and `arith` one variable's. A statement neither reads stays undecided, so the
/// call it guards stays written, and a premise `ring` cannot read is dropped.
pub fn holds(premises: &[Formula], statement: &Formula) -> bool {
    match memo::decided(premises, statement) {
        Some(held) => held,
        None => {
            let held = settle(premises, statement);
            memo::keep_decided(premises, statement, held);
            held
        }
    }
}

fn settle(premises: &[Formula], statement: &Formula) -> bool {
    let mut read = Vec::new();
    for premise in premises {
        expand(premise, &mut read);
    }
    let read: Vec<Formula> = read.into_iter().filter(crate::ring::reads).collect();
    crate::ring::entails(&read, statement) || crate::arith::entails(&read, statement)
}

/// The answers this check has already given: a guard `holds` decided and the premises a binder was
/// read under. Rewriting asks the same guard at every node of every pass, so an answer is kept
/// against the whole of its input and read again only for an input the whole of which agrees.
pub(crate) mod memo {
    use std::cell::RefCell;
    use std::collections::HashMap;
    use std::collections::hash_map::DefaultHasher;
    use std::hash::{Hash, Hasher};
    use std::rc::Rc;

    use ast::Formula;

    /// The identity of a premise list: the slice a walk is reading, which is one storage for as long
    /// as the walk borrows it. The content is stored beside the answer, so a reused address that
    /// holds other premises misses instead of reading an answer about the ones it held before.
    #[derive(Clone, Copy, PartialEq, Eq, Hash)]
    struct List {
        at: usize,
        len: usize,
    }

    impl List {
        fn of(premises: &[Formula]) -> List {
            List {
                at: premises.as_ptr() as usize,
                len: premises.len(),
            }
        }
    }

    type Decision = ((Vec<Formula>, Formula), bool);
    type Scoping = ((Vec<Formula>, String), Rc<Vec<Formula>>);

    thread_local! {
        static DECIDED: RefCell<HashMap<(List, u64), Decision>> = RefCell::new(HashMap::new());
        static SCOPED: RefCell<HashMap<(List, String), Scoping>> = RefCell::new(HashMap::new());
    }

    /// The decision's input digested by its statement alone: the premises are the key's own identity.
    fn goal_digest(statement: &Formula) -> u64 {
        let mut digest = DefaultHasher::new();
        statement.hash(&mut digest);
        digest.finish()
    }

    pub fn decided(premises: &[Formula], statement: &Formula) -> Option<bool> {
        let at = List::of(premises);
        DECIDED.with(|held| {
            let held = held.borrow();
            let entry = held.get(&(at, goal_digest(statement)))?;
            let ((held, goal), answer) = entry;
            (held.as_slice() == premises && goal == statement).then_some(*answer)
        })
    }

    pub fn keep_decided(premises: &[Formula], statement: &Formula, answer: bool) {
        let at = List::of(premises);
        DECIDED.with(|held| {
            held.borrow_mut().insert(
                (at, goal_digest(statement)),
                ((premises.to_vec(), statement.clone()), answer),
            );
        });
    }

    pub fn scoped(premises: &[Formula], variable: &str) -> Option<Rc<Vec<Formula>>> {
        let at = List::of(premises);
        SCOPED.with(|held| {
            let held = held.borrow();
            let entry = held.get(&(at, variable.to_owned()))?;
            let ((content, name), scope) = entry;
            (content.as_slice() == premises && name == variable).then(|| Rc::clone(scope))
        })
    }

    pub fn keep_scoped(premises: &[Formula], variable: &str, scope: &[Formula]) {
        let at = List::of(premises);
        SCOPED.with(|held| {
            held.borrow_mut().insert(
                (at, variable.to_owned()),
                (
                    (premises.to_vec(), variable.to_owned()),
                    Rc::new(scope.to_vec()),
                ),
            );
        });
    }

    pub fn clear() {
        DECIDED.with(|held| held.borrow_mut().clear());
        SCOPED.with(|held| held.borrow_mut().clear());
    }
}

/// The constraints a premise states, read through the conjunction and the set it mentions: `a && b` is
/// two premises, and `v in {n in Z: P}` is `v in Z` and `P` at `v`. A set a name stands for is a
/// definition, so this is the reading the unfold makes.
fn expand(premise: &Formula, into: &mut Vec<Formula>) {
    match premise {
        Formula::And(left, right) => {
            expand(left, into);
            expand(right, into);
        }
        Formula::Atom(Atom::In(value, set)) => {
            let Term::Comprehend(bind) = set else {
                into.push(premise.clone());
                return;
            };
            into.push(Formula::Atom(Atom::In(value.clone(), bind.set.clone())));
            let body =
                crate::subst::substitute(&bind.body, &bind.var, value, &mut Fresh::default());
            expand(&body, into);
        }
        _ => into.push(premise.clone()),
    }
}

/// Whether every recursive call's measure is a non-negative integer strictly below the calling
/// value's, or its matched argument is related to the arm's by the stated well-founded relation.
pub fn decrease(
    function: &Function,
    clauses: &Clauses,
    env: &crate::env::Env,
    normalize: &dyn Fn(&Term) -> Result<Term, String>,
    peers: &BTreeSet<Name>,
) -> Result<(), String> {
    let name = function.name.as_str();
    let mut recursive = peers.clone();
    recursive.insert(function.name.clone());
    let Some(decreasing) = &function.decreasing else {
        return Ok(());
    };
    let Some(position) = function.matched_position() else {
        return Err(format!(
            "{name} states the measure `{decreasing}` and matches on {}, which is no parameter",
            function.matched
        ));
    };
    if let Decreasing::Relation(relation) = decreasing {
        let subject = format!("{name} descends on `{}`", relation.relation);
        check_well_founded(&subject, &relation.relation, &relation.well_founded, env)?;
    }
    if let Decreasing::Measure(measure) = decreasing {
        if measure.single() {
            if let Some(size) = declared_measure(function, measure, env)? {
                return decrease_by_size(
                    function, clauses, measure, &size, position, normalize, &recursive,
                );
            }
        } else {
            let sizes = measure_sizes(function, measure, env)?;
            if sizes.iter().any(Option::is_some) {
                return decrease_by_sized(
                    function, clauses, measure, &sizes, position, normalize, &recursive,
                );
            }
        }
    }
    let matched = function.params[position].name().to_owned();
    for arm in &function.arms {
        let Some(constructor) = clauses.position(&arm.constructor) else {
            continue;
        };
        let fields: Vec<Term> = arm.binders.iter().cloned().map(Term::Var).collect();
        let mut facts = clauses.guard(constructor, &Term::Var(matched.clone()), &fields);
        match decreasing {
            Decreasing::Measure(measure) => {
                // The matched parameter is the clause's own term, so `succ` measures the predecessor.
                let bindings: Vec<(&str, Term)> = function
                    .params
                    .iter()
                    .map(|param| {
                        let bound = if param.name() == matched {
                            clauses.applied(constructor, fields.clone())
                        } else {
                            Term::Var(param.name().to_owned())
                        };
                        (param.name(), bound)
                    })
                    .collect();
                let measured = measure
                    .components
                    .iter()
                    .map(|component| measured(name, component, measure, &bindings, normalize))
                    .collect::<Result<Vec<Term>, String>>()?;
                let mut walk = Measure {
                    function,
                    normalize,
                    recursive: &recursive,
                    below: Below::Measure {
                        measure,
                        measured: &measured,
                    },
                };
                match &arm.body {
                    Body::Term(body) => walk.term(body, &mut facts)?,
                    Body::Formula(body) => walk.formula(body, &mut facts)?,
                }
            }
            Decreasing::Relation(relation) => {
                let arm_value = clauses.applied(constructor, fields);
                let mut walk = Measure {
                    function,
                    normalize,
                    recursive: &recursive,
                    below: Below::Relation {
                        relation: &relation.relation,
                        env,
                        arm_value,
                    },
                };
                match &arm.body {
                    Body::Term(body) => walk.term(body, &mut facts)?,
                    Body::Formula(body) => walk.formula(body, &mut facts)?,
                }
            }
        }
    }
    Ok(())
}

/// Every arm's calls are below the arm's value read through `Size`: the definition's equations are
/// unfolded at the arm and at each call, the sizes they leave are the arithmetic's variables, and the
/// decrease is a linear fact over them that `ring`/`arith` decide.
fn decrease_by_size(
    function: &Function,
    clauses: &Clauses,
    measure: &ast::Measure,
    size: &SizeShape,
    position: usize,
    normalize: &dyn Fn(&Term) -> Result<Term, String>,
    recursive: &BTreeSet<Name>,
) -> Result<(), String> {
    let name = function.name.as_str();
    let component = measure
        .component()
        .expect("a declared-sort measure is one component");
    let matched = function.params[position].name().to_owned();
    for arm in &function.arms {
        let Some(constructor) = clauses.position(&arm.constructor) else {
            continue;
        };
        let fields: Vec<Term> = arm.binders.iter().cloned().map(Term::Var).collect();
        let mut facts = clauses.guard(constructor, &Term::Var(matched.clone()), &fields);
        let bindings: Vec<(&str, Term)> = function
            .params
            .iter()
            .map(|param| {
                let bound = if param.name() == matched {
                    clauses.applied(constructor, fields.clone())
                } else {
                    Term::Var(param.name().to_owned())
                };
                (param.name(), bound)
            })
            .collect();
        let measured = measured(name, component, measure, &bindings, normalize)?;
        let mut walk = Measure {
            function,
            normalize,
            recursive,
            below: Below::Size {
                size,
                measure,
                component,
                field_binders: &arm.binders,
                measured: &measured,
            },
        };
        match &arm.body {
            Body::Term(body) => walk.term(body, &mut facts)?,
            Body::Formula(body) => walk.formula(body, &mut facts)?,
        }
    }
    Ok(())
}

/// Every arm's calls are below a lexicographic tuple whose positions may include a declared-sort
/// size: each such position is unfolded from its definition's equations and the tuple is compared
/// position by position, the equalities the earlier positions earn assumed for the later ones.
fn decrease_by_sized(
    function: &Function,
    clauses: &Clauses,
    measure: &ast::Measure,
    sizes: &[Option<SizeShape>],
    position: usize,
    normalize: &dyn Fn(&Term) -> Result<Term, String>,
    recursive: &BTreeSet<Name>,
) -> Result<(), String> {
    let name = function.name.as_str();
    let matched = function.params[position].name().to_owned();
    for arm in &function.arms {
        let Some(constructor) = clauses.position(&arm.constructor) else {
            continue;
        };
        let fields: Vec<Term> = arm.binders.iter().cloned().map(Term::Var).collect();
        let mut facts = clauses.guard(constructor, &Term::Var(matched.clone()), &fields);
        let bindings: Vec<(&str, Term)> = function
            .params
            .iter()
            .map(|param| {
                let bound = if param.name() == matched {
                    clauses.applied(constructor, fields.clone())
                } else {
                    Term::Var(param.name().to_owned())
                };
                (param.name(), bound)
            })
            .collect();
        let (measured, premises) = sized_values(name, measure, sizes, &bindings, normalize)?;
        let mut walk = Measure {
            function,
            normalize,
            recursive,
            below: Below::Sized {
                measure,
                sizes,
                field_binders: &arm.binders,
                measured: &measured,
                premises: &premises,
            },
        };
        match &arm.body {
            Body::Term(body) => walk.term(body, &mut facts)?,
            Body::Formula(body) => walk.formula(body, &mut facts)?,
        }
    }
    Ok(())
}

/// The declared-sort measure a `decreasing` line states, when it states one: one component, an
/// application of a definition whose one parameter is at a declared sort into the integers, read at the
/// sort its argument is at. `None` for a `Z` measure, and the refusal for a measure that is no such thing.
fn declared_measure(
    function: &Function,
    measure: &ast::Measure,
    env: &crate::env::Env,
) -> Result<Option<SizeShape>, String> {
    let name = function.name.as_str();
    let component = measure
        .component()
        .expect("a single measure has its one component");
    let Term::Call(cited, args) = component else {
        return Ok(None);
    };
    let [argument] = args.as_slice() else {
        return Ok(None);
    };
    let Some(shape) = env.size_shape(cited) else {
        let what = if env.lemma(cited).is_some() {
            "a lemma"
        } else if env.relation(cited).is_some() {
            "a relation"
        } else if env.defines(cited) || env.function(cited).is_some() {
            "a definition of no declared sort into `Z`"
        } else {
            return Ok(None);
        };
        return Err(format!(
            "{name}'s measure `{measure}` names `{cited}`, and `{cited}` is {what}: a measure into a \
             declared sort is a definition of that sort into `Z`, whose equations the kernel unfolds"
        ));
    };
    Ok(Some(size_component(
        function, measure, cited, argument, shape?,
    )?))
}

/// The shapes of a measure's components, one per position: `Some` for a position that names a
/// declared-sort size and `None` for a `Z` expression the arithmetic reads directly.
fn measure_sizes(
    function: &Function,
    measure: &ast::Measure,
    env: &crate::env::Env,
) -> Result<Vec<Option<SizeShape>>, String> {
    let mut sizes = Vec::with_capacity(measure.components.len());
    for component in &measure.components {
        let Term::Call(cited, args) = component else {
            sizes.push(None);
            continue;
        };
        let [argument] = args.as_slice() else {
            sizes.push(None);
            continue;
        };
        let Some(shape) = env.size_shape(cited) else {
            sizes.push(None);
            continue;
        };
        sizes.push(Some(size_component(
            function, measure, cited, argument, shape?,
        )?));
    }
    Ok(sizes)
}

fn size_component(
    function: &Function,
    measure: &ast::Measure,
    cited: &str,
    argument: &Term,
    shape: SizeShape,
) -> Result<SizeShape, String> {
    let name = function.name.as_str();
    let Term::Var(parameter) = argument else {
        return Err(format!(
            "{name}'s measure `{measure}` reads `{argument}`, and a measure into a declared sort reads \
             a parameter of the definition, whose sort `{cited}` is defined at"
        ));
    };
    let sort = function
        .params
        .iter()
        .find(|held| held.name() == parameter)
        .and_then(|held| match held {
            Param::Value { sort, .. } => sort.as_ref(),
            Param::Predicate { .. } => None,
        })
        .map(sort_of_name);
    let Some(sort) = sort else {
        return Err(format!(
            "{name}'s measure `{measure}` reads `{parameter}`, which is no parameter of the \
             definition at a declared sort"
        ));
    };
    let mut probe = crate::sort::Sorts::default();
    if !probe.compatible(&sort, &shape.sort) {
        return Err(format!(
            "{name}'s measure `{measure}` reads `{parameter}`, at {sort}, and `{cited}` is defined on \
             {}: a measure into a declared sort is a definition of the sort it measures",
            shape.sort
        ));
    }
    Ok(shape)
}

/// The set term of a sort's elements, as a formula writes it: a row's constant, a family's own
/// constant, and a declared sort's name.
pub(crate) fn sort_set(sort: &SortName) -> Term {
    match sort {
        SortName::Opaque(name) => Term::Var(name.clone()),
        other => ast::sort::constant(other),
    }
}

/// The first-order well-foundedness of `relation` on `sort`: every non-empty subset of the sort has a
/// `relation`-minimal element.
fn well_founded_formula(relation: &str, sort: &SortName) -> Formula {
    let set = sort_set(sort);
    let subset = Term::Power(Box::new(set.clone()));
    let member = |variable: &str, container: &str| {
        Formula::Atom(Atom::In(
            Term::Var(variable.to_owned()),
            Term::Var(container.to_owned()),
        ))
    };
    let nonempty = Formula::Some(Bind {
        var: "x".to_owned(),
        set: set.clone(),
        body: member("x", "A").boxed(),
    });
    let minimal = Formula::And(
        member("m", "A").boxed(),
        Formula::All(Bind {
            var: "y".to_owned(),
            set: set.clone(),
            body: Formula::Imply(
                member("y", "A").boxed(),
                Formula::Not(
                    Formula::Atom(Atom::Call(
                        relation.to_owned(),
                        vec![Term::Var("y".to_owned()), Term::Var("m".to_owned())],
                    ))
                    .boxed(),
                )
                .boxed(),
            )
            .boxed(),
        })
        .boxed(),
    );
    let exists = Formula::Some(Bind {
        var: "m".to_owned(),
        set: set.clone(),
        body: minimal.boxed(),
    });
    Formula::All(Bind {
        var: "A".to_owned(),
        set: subset,
        body: Formula::Imply(nonempty.boxed(), exists.boxed()).boxed(),
    })
}

/// Check the stated relation and the lemma that proves it well-founded: `R` is a declared relation of
/// two columns at one sort and `W` a closed proved lemma stating its minimal-element form. `subject`
/// is the caller's phrase, so the recursion and the induction rule cannot disagree.
pub fn check_well_founded(
    subject: &str,
    relation: &str,
    well_founded: &str,
    env: &crate::env::Env,
) -> Result<SortName, String> {
    let Some(shape) = env.relation(relation) else {
        return Err(format!(
            "{subject}, and `{relation}` is no declared relation"
        ));
    };
    if !shape.predicates.is_empty() {
        return Err(format!(
            "{subject}, and `{relation}` takes relation parameters and is no fixed relation of two \
             columns"
        ));
    }
    if shape.columns.len() != 2 {
        return Err(format!(
            "{subject}, and `{relation}` states {} column(s), and a well-founded relation relates \
             two values",
            shape.columns.len()
        ));
    }
    let sort = shape.columns[0].1.clone();
    if shape.columns[1].1 != sort {
        return Err(format!(
            "{subject}, and `{relation}`'s columns are at {} and at {}, and a well-founded relation \
             relates two values of one sort",
            shape.columns[0].1, shape.columns[1].1
        ));
    }
    let Some(signature) = env.lemma(well_founded) else {
        return Err(format!(
            "{subject}, and the well-foundedness the line cites, `{well_founded}`, is no lemma"
        ));
    };
    if !signature.params.is_empty() || !signature.given.is_empty() {
        return Err(format!(
            "{subject}, and `{well_founded}` takes parameters or premises, and well-foundedness is a \
             closed statement"
        ));
    }
    if !env.is_proved(well_founded) {
        return Err(format!(
            "{subject}, and `{well_founded}` is not proved here, so the principle it stands for is \
             assumed rather than checked"
        ));
    }
    let expected = well_founded_formula(relation, &sort);
    let stated = env.normalize(&signature.prove)?;
    let normalized = env.normalize(&expected)?;
    if canonical_formula(&stated) != canonical_formula(&normalized) {
        return Err(format!(
            "{subject}, and `{well_founded}` states `{}`, and well-foundedness of `{relation}` on \
             {sort} is `{expected}`",
            signature.prove
        ));
    }
    Ok(sort)
}

/// Whether a clause's conclusion pattern matches the target term, binding the clause's variables.
fn match_pattern(
    pattern: &Term,
    target: &Term,
    variables: &BTreeSet<Name>,
    bindings: &mut Vec<(Name, Term)>,
) -> bool {
    match pattern {
        Term::Var(name) if variables.contains(name) => {
            match bindings.iter().find(|(held, _)| held == name) {
                Some((_, bound)) => bound == target,
                None => {
                    bindings.push((name.clone(), target.clone()));
                    true
                }
            }
        }
        Term::Call(name, arguments) => match target {
            Term::Call(called, targets) if called == name && arguments.len() == targets.len() => {
                arguments
                    .iter()
                    .zip(targets)
                    .all(|(argument, target)| match_pattern(argument, target, variables, bindings))
            }
            _ => false,
        },
        Term::Cons(head, tail) => match target {
            Term::Cons(other_head, other_tail) => {
                match_pattern(head, other_head, variables, bindings)
                    && match_pattern(tail, other_tail, variables, bindings)
            }
            _ => false,
        },
        _ => pattern == target,
    }
}

/// Whether the relation holds of `left` and `right`, proved from its clauses and the arm's facts.
fn relation_holds(
    env: &crate::env::Env,
    relation: &str,
    facts: &[Formula],
    left: &Term,
    right: &Term,
    depth: usize,
) -> bool {
    if depth == 0 {
        return false;
    }
    let Some(count) = env.relation_clauses(relation) else {
        return false;
    };
    for index in 0..count {
        let Some((parameters, premises, conclusion)) = env.relations().clause_fact(relation, index)
        else {
            continue;
        };
        let Formula::Atom(Atom::Call(_, arguments)) = conclusion else {
            continue;
        };
        if arguments.len() != 2 {
            continue;
        }
        let variables: BTreeSet<Name> = parameters
            .iter()
            .filter_map(|param| match param {
                Param::Value { name, .. } => Some(name.clone()),
                Param::Predicate { .. } => None,
            })
            .collect();
        let mut bindings = Vec::new();
        if !match_pattern(&arguments[0], left, &variables, &mut bindings)
            || !match_pattern(&arguments[1], right, &variables, &mut bindings)
        {
            continue;
        }
        if variables
            .iter()
            .any(|variable| !bindings.iter().any(|(held, _)| held == variable))
        {
            // A clause whose existential variables the conclusion does not determine needs a witness
            // no guard names, so the kernel does not guess one.
            continue;
        }
        let recursive = env
            .relations()
            .recursive(relation, index)
            .map(<[bool]>::to_vec)
            .unwrap_or_default();
        let mut proved = true;
        for (premise, recursive) in premises.iter().zip(&recursive) {
            let mut instantiated = premise.clone();
            for (name, term) in &bindings {
                instantiated = substitute_formula(&instantiated, name, term, &mut Fresh::default());
            }
            if *recursive {
                let Formula::Atom(Atom::Call(_, nested)) = &instantiated else {
                    proved = false;
                    break;
                };
                if nested.len() != 2
                    || !relation_holds(env, relation, facts, &nested[0], &nested[1], depth - 1)
                {
                    proved = false;
                    break;
                }
            } else if !decided(facts, &instantiated) {
                proved = false;
                break;
            }
        }
        if proved {
            return true;
        }
    }
    false
}

/// One component of the arm's measure, at the clause's own fields.
fn measured(
    name: &str,
    component: &Term,
    measure: &ast::Measure,
    bindings: &[(&str, Term)],
    normalize: &dyn Fn(&Term) -> Result<Term, String>,
) -> Result<Term, String> {
    let written = substitute(component, bindings).ok_or_else(|| not_linear(name, measure))?;
    normalize(&written)
}

/// The refusal a measure the kernel cannot read earns.
fn not_linear(name: &str, measure: &ast::Measure) -> String {
    format!(
        "{name}'s measure `{measure}` is no integer expression over the parameters, and a measure is \
         what the kernel checks a recursive call against"
    )
}

/// What one arm's calls are checked against.
enum Below<'a> {
    Measure {
        measure: &'a ast::Measure,
        measured: &'a [Term],
    },
    /// A defined-sort measure: the arm and call read through its equations.
    Size {
        size: &'a SizeShape,
        measure: &'a ast::Measure,
        component: &'a Term,
        field_binders: &'a [Name],
        measured: &'a Term,
    },
    /// A lexicographic tuple with a declared-sort size position.
    Sized {
        measure: &'a ast::Measure,
        sizes: &'a [Option<SizeShape>],
        field_binders: &'a [Name],
        measured: &'a [Term],
        premises: &'a [Formula],
    },
    Relation {
        relation: &'a str,
        env: &'a crate::env::Env,
        arm_value: Term,
    },
}

/// One arm's body, walked with the facts in force: the clause's guard, and the conditions the `cond`
/// branches around a call assume.
struct Measure<'a> {
    function: &'a Function,
    recursive: &'a BTreeSet<Name>,
    below: Below<'a>,
    normalize: &'a dyn Fn(&Term) -> Result<Term, String>,
}

impl Measure<'_> {
    /// Every call in the term is below the measure.
    fn term(&mut self, term: &Term, facts: &mut Vec<Formula>) -> Result<(), String> {
        if let Term::Call(called, args) = term
            && self.recursive.contains(called)
        {
            self.call(term, args, facts)?;
        }
        self.walk(term, facts)
    }

    /// Every call in the statement is below the measure.
    fn formula(&mut self, formula: &Formula, facts: &mut Vec<Formula>) -> Result<(), String> {
        match formula {
            Formula::Atom(atom) => {
                self.atom(atom, facts)?;
            }
            Formula::Not(inner) => self.formula(inner, facts)?,
            Formula::And(a, b) | Formula::Or(a, b) | Formula::Imply(a, b) => {
                self.formula(a, facts)?;
                self.formula(b, facts)?;
            }
            Formula::All(bind) | Formula::Some(bind) => {
                self.term(&bind.set, facts)?;
                self.formula(&bind.body, facts)?;
            }
            Formula::Let(bind) => {
                self.term(&bind.value, facts)?;
                self.formula(&bind.body, facts)?;
            }
        }
        Ok(())
    }

    fn atom(&mut self, atom: &Atom, facts: &mut Vec<Formula>) -> Result<(), String> {
        match atom {
            Atom::Eq(a, b) | Atom::Lt(a, b) | Atom::In(a, b) => {
                self.term(a, facts)?;
                self.term(b, facts)?;
            }
            Atom::Call(name, args) => {
                if self.recursive.contains(name) {
                    self.call(&Term::Call(name.clone(), args.clone()), args, facts)?;
                }
                for argument in args {
                    self.term(argument, facts)?;
                }
            }
            Atom::Falsum => {}
        }
        Ok(())
    }

    /// The subterms of a term, a `cond`'s two arms assuming its condition and its negation.
    fn walk(&mut self, term: &Term, facts: &mut Vec<Formula>) -> Result<(), String> {
        if let Term::Cond(condition, taken, otherwise) = term {
            self.formula(condition, facts)?;
            facts.push((**condition).clone());
            self.term(taken, facts)?;
            facts.pop();
            facts.push(Formula::Not(condition.clone()));
            self.term(otherwise, facts)?;
            facts.pop();
        }
        for child in children(term) {
            self.term(&child, facts)?;
        }
        Ok(())
    }

    /// One recursive call, checked below the arm's measure or by the stated relation.
    fn call(&self, written: &Term, args: &[Term], facts: &[Formula]) -> Result<(), String> {
        let name = self.function.name.as_str();
        if args.len() != self.function.params.len() {
            return Err(format!(
                "{name} takes {} argument(s), and `{written}` supplies {}",
                self.function.params.len(),
                args.len()
            ));
        }
        match &self.below {
            Below::Measure {
                measure,
                measured: arm,
            } => {
                let bindings: Vec<(&str, Term)> = self
                    .function
                    .params
                    .iter()
                    .zip(args)
                    .map(|(param, argument)| (param.name(), argument.clone()))
                    .collect();
                let called = measure
                    .components
                    .iter()
                    .map(|component| measured(name, component, measure, &bindings, self.normalize))
                    .collect::<Result<Vec<Term>, String>>()?;
                // A later position assumes the equalities the earlier ones earn.
                let mut assumed: Vec<Formula> = facts.to_vec();
                let zero = Term::Int(0);
                let depth = called.len().min(arm.len());
                for index in 0..depth {
                    let below = less(&called[index], &arm[index]);
                    let nonneg = Formula::Not(less(&called[index], &zero).boxed());
                    if decided(&assumed, &nonneg) && decided(&assumed, &below) {
                        return Ok(());
                    }
                    if index + 1 == depth {
                        break;
                    }
                    let equal = Formula::Atom(Atom::Eq(called[index].clone(), arm[index].clone()));
                    if !decided(&assumed, &equal) {
                        break;
                    }
                    assumed.push(equal);
                }
                Err(self.refusal(written, &called, facts.len()))
            }
            Below::Size {
                size,
                measure,
                component,
                field_binders,
                measured: arm,
            } => {
                let bindings: Vec<(&str, Term)> = self
                    .function
                    .params
                    .iter()
                    .zip(args)
                    .map(|(param, argument)| (param.name(), argument.clone()))
                    .collect();
                let called = measured(name, component, measure, &bindings, self.normalize)?;
                let mut positions = Positions::default();
                let left = positions.read(&called, &size.name);
                let right = positions.read(arm, &size.name);
                let mut assumed: Vec<Formula> = facts.to_vec();
                assumed.extend(positions.nonnegative());
                if proves(&assumed, &less(&left, &right)) {
                    return Ok(());
                }
                Err(self.size_refusal(written, &called, arm, size, field_binders))
            }
            Below::Sized {
                measure,
                sizes,
                field_binders,
                measured: arm,
                premises,
            } => {
                let bindings: Vec<(&str, Term)> = self
                    .function
                    .params
                    .iter()
                    .zip(args)
                    .map(|(param, argument)| (param.name(), argument.clone()))
                    .collect();
                let (called, call_premises) =
                    sized_values(name, measure, sizes, &bindings, self.normalize)?;
                let mut assumed: Vec<Formula> = facts.to_vec();
                assumed.extend(call_premises);
                assumed.extend(premises.iter().cloned());
                let zero = Term::Int(0);
                let depth = called.len().min(arm.len());
                for index in 0..depth {
                    let nonneg = Formula::Not(less(&called[index], &zero).boxed());
                    let below = less(&called[index], &arm[index]);
                    if proves(&assumed, &nonneg) && proves(&assumed, &below) {
                        return Ok(());
                    }
                    if index + 1 == depth {
                        break;
                    }
                    let equal = Formula::Atom(Atom::Eq(called[index].clone(), arm[index].clone()));
                    if !proves(&assumed, &equal) {
                        break;
                    }
                    assumed.push(equal);
                }
                Err(self.sized_refusal(
                    written,
                    &called,
                    arm,
                    measure,
                    sizes,
                    field_binders,
                    facts.len(),
                ))
            }
            Below::Relation {
                relation,
                env,
                arm_value,
            } => {
                let position = self.function.matched_position().expect(
                    "a definition the caller matched a parameter of positions that parameter",
                );
                let left = (self.normalize)(&args[position])?;
                let right = (self.normalize)(arm_value)?;
                if relation_holds(env, relation, facts, &left, &right, 16) {
                    return Ok(());
                }
                Err(format!(
                    "{name}'s call `{written}` does not descend the relation `{relation}`: the \
                     kernel cannot prove `{relation}({left}, {right})` from the relation's clauses \
                     and the {count} fact(s) the arm assumes, so the tuple `({left}, {right})` \
                     fails to descend",
                    count = facts.len()
                ))
            }
        }
    }

    /// The refusal a call under a declared-sort measure earns: a call whose argument the equations
    /// leave unreduced is one the equations decide nothing about, and any other is a decrease the
    /// arithmetic cannot close.
    #[allow(clippy::too_many_arguments)]
    fn size_refusal(
        &self,
        written: &Term,
        called: &Term,
        arm: &Term,
        size: &SizeShape,
        field_binders: &[Name],
    ) -> String {
        let name = self.function.name.as_str();
        let undecided = |term: &Term| -> Option<String> {
            let Term::Call(cited, args) = term else {
                return None;
            };
            if cited != &size.name {
                return None;
            }
            let written: Vec<String> = args.iter().map(ToString::to_string).collect();
            match args.as_slice() {
                [Term::Var(argument)] if field_binders.iter().any(|held| held == argument) => None,
                _ => Some(written.join(", ")),
            }
        };
        if let Some(argument) = undecided(called) {
            return format!(
                "{name}'s call `{written}` reads `{called}`, and `{}`'s equations do not decide the \
                 form of `{argument}`: it is no field the arm binds and no term the arm builds, so \
                 the call's size stays an unreduced position and the arm's `{arm}` is no `Z` \
                 expression it could be below",
                size.name,
            );
        }
        format!(
            "{name}'s call `{written}` does not decrease the measure `{}({})`: the kernel unfolds \
             `{}` at the call and at the arm, reads the sizes its equations leave as the arithmetic's \
             own variables, and cannot prove that `{called}` is below `{arm}` from the nonnegativity \
             of every one of them and the facts the arm assumes",
            size.name, size.parameter, size.name,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn sized_refusal(
        &self,
        written: &Term,
        called: &[Term],
        arm: &[Term],
        measure: &ast::Measure,
        sizes: &[Option<SizeShape>],
        field_binders: &[Name],
        facts: usize,
    ) -> String {
        let name = self.function.name.as_str();
        for (component, size) in called.iter().zip(sizes) {
            let Some(size) = size else { continue };
            if let Term::Call(cited, args) = component
                && cited == &size.name
            {
                let arguments: Vec<String> = args.iter().map(ToString::to_string).collect();
                let decided = matches!(
                    args.as_slice(),
                    [Term::Var(argument)] if field_binders.iter().any(|held| held == argument)
                );
                if !decided {
                    return format!(
                        "{name}'s call `{written}` reads `{component}`, and `{}`'s equations do not \
                         decide the form of `{}`: it is no field the arm binds and no term the arm \
                         builds, so the call's size stays an unreduced position and the measure \
                         `{measure}` is no `Z` tuple it could be below",
                        size.name,
                        arguments.join(", "),
                    );
                }
            }
        }
        let mut obligations = Vec::new();
        for index in 0..called.len().min(arm.len()) {
            let mut want = String::new();
            for before in 0..index {
                if before > 0 {
                    want.push_str(" and ");
                }
                want.push_str(&format!("`{} = {}`", called[before], arm[before]));
            }
            if index > 0 {
                want.push_str(" and ");
            }
            want.push_str(&format!(
                "`{}` a non-negative integer below `{}`",
                called[index], arm[index]
            ));
            obligations.push(format!("position {} wants {want}", index + 1));
        }
        format!(
            "{name}'s call `{written}` does not decrease the measure `{measure}`: the kernel cannot \
             prove that the call is below the arm at any position of the tuple, where {}, from the \
             {facts} fact(s) the arm assumes",
            obligations.join("; ")
        )
    }

    /// The refusal a call that decreases at no position earns: the obligations it had to meet, and
    /// the facts the arm gave it.
    fn refusal(&self, written: &Term, called: &[Term], facts: usize) -> String {
        let name = self.function.name.as_str();
        let Below::Measure { measure, measured } = &self.below else {
            unreachable!("a relation refusal is formatted at the call")
        };
        if measure.single() {
            let (called, held) = (called[0].clone(), measured[0].clone());
            let zero = Term::Int(0);
            let nonneg = Formula::Not(less(&called, &zero).boxed());
            let below = less(&called, &held);
            return format!(
                "{name}'s call `{written}` does not decrease the measure `{measure}`: the kernel \
                 cannot prove `{nonneg}` (the call's measure `{called}` is non-negative) and `{below}` \
                 from the {facts} fact(s) the arm assumes"
            );
        }
        let mut obligations = Vec::new();
        for index in 0..called.len().min(measured.len()) {
            let mut want = String::new();
            for before in 0..index {
                if before > 0 {
                    want.push_str(" and ");
                }
                want.push_str(&format!("`{} = {}`", called[before], measured[before]));
            }
            if index > 0 {
                want.push_str(" and ");
            }
            want.push_str(&format!(
                "`{}` a non-negative integer below `{}`",
                called[index], measured[index]
            ));
            obligations.push(format!("position {} wants {want}", index + 1));
        }
        format!(
            "{name}'s call `{written}` does not decrease the measure `{measure}`: the kernel cannot \
             prove that the call is below the arm at any position of the tuple, where {}, from the \
             {facts} fact(s) the arm assumes",
            obligations.join("; ")
        )
    }
}

/// The measure's components at one call or arm: each size position read through its definition's
/// equations and its unreduced values named as variables, with those variables' nonnegativity.
fn sized_values(
    name: &str,
    measure: &ast::Measure,
    sizes: &[Option<SizeShape>],
    bindings: &[(&str, Term)],
    normalize: &dyn Fn(&Term) -> Result<Term, String>,
) -> Result<(Vec<Term>, Vec<Formula>), String> {
    let mut values = Vec::with_capacity(measure.components.len());
    let mut premises = Vec::new();
    for (component, size) in measure.components.iter().zip(sizes) {
        let written = measured(name, component, measure, bindings, normalize)?;
        match size {
            Some(shape) => {
                let mut positions = Positions::default();
                let read = positions.read(&written, &shape.name);
                premises.extend(positions.nonnegative());
                values.push(read);
            }
            None => values.push(written),
        }
    }
    Ok((values, premises))
}

/// `left < right`, as a statement.
fn less(left: &Term, right: &Term) -> Formula {
    Formula::Atom(Atom::Lt(left.clone(), right.clone()))
}

/// The `Z` positions an unfolded size measure leaves: each application the equations did not reduce
/// stands for one value, which the arithmetic reads as a variable of its own, and which is nonnegative
/// because the definition's arms are. One table per call, so a size both sides read is one variable.
#[derive(Default)]
struct Positions {
    bound: Vec<(Term, Term)>,
}

impl Positions {
    /// The term with each unreduced size value named as a variable, consistently across the calls of
    /// one obligation.
    fn read(&mut self, term: &Term, size: &str) -> Term {
        if let Term::Call(cited, _) = term
            && cited == size
        {
            if let Some((_, held)) = self.bound.iter().find(|(atom, _)| atom == term) {
                return held.clone();
            }
            let held = Term::Var(term.to_string());
            self.bound.push((term.clone(), held.clone()));
            return held;
        }
        match term {
            Term::Add(a, b) => Term::Add(self.read(a, size).boxed(), self.read(b, size).boxed()),
            Term::Sub(a, b) => Term::Sub(self.read(a, size).boxed(), self.read(b, size).boxed()),
            Term::Mul(a, b) => Term::Mul(self.read(a, size).boxed(), self.read(b, size).boxed()),
            Term::Cond(condition, taken, otherwise) => Term::Cond(
                self.read_formula(condition, size).boxed(),
                self.read(taken, size).boxed(),
                self.read(otherwise, size).boxed(),
            ),
            other => other.clone(),
        }
    }

    fn read_formula(&mut self, formula: &Formula, size: &str) -> Formula {
        match formula {
            Formula::Atom(Atom::Eq(a, b)) => {
                Formula::Atom(Atom::Eq(self.read(a, size), self.read(b, size)))
            }
            Formula::Atom(Atom::Lt(a, b)) => {
                Formula::Atom(Atom::Lt(self.read(a, size), self.read(b, size)))
            }
            Formula::Atom(Atom::In(a, b)) => {
                Formula::Atom(Atom::In(self.read(a, size), self.read(b, size)))
            }
            Formula::Atom(Atom::Call(called, args)) => Formula::Atom(Atom::Call(
                called.clone(),
                args.iter().map(|arg| self.read(arg, size)).collect(),
            )),
            Formula::Atom(Atom::Falsum) => Formula::Atom(Atom::Falsum),
            Formula::Not(inner) => Formula::Not(self.read_formula(inner, size).boxed()),
            Formula::And(a, b) => Formula::And(
                self.read_formula(a, size).boxed(),
                self.read_formula(b, size).boxed(),
            ),
            Formula::Or(a, b) => Formula::Or(
                self.read_formula(a, size).boxed(),
                self.read_formula(b, size).boxed(),
            ),
            Formula::Imply(a, b) => Formula::Imply(
                self.read_formula(a, size).boxed(),
                self.read_formula(b, size).boxed(),
            ),
            other => other.clone(),
        }
    }

    /// The premises the obligation holds: each named position is a nonnegative integer.
    fn nonnegative(&self) -> Vec<Formula> {
        self.bound
            .iter()
            .map(|(_, held)| Formula::Not(less(held, &Term::Int(0)).boxed()))
            .collect()
    }
}

/// Whether the arm's facts decide the statement, at every axis they name or at the one axis the
/// statement's own variables are on: the interval solver reads one variable, so a fact about another
/// variable is no help to it and is left out of the second reading.
fn decided(premises: &[Formula], statement: &Formula) -> bool {
    if holds(premises, statement) {
        return true;
    }
    let named = free_vars(statement);
    let narrowed: Vec<Formula> = premises
        .iter()
        .filter(|premise| free_vars(premise).iter().any(|held| named.contains(held)))
        .cloned()
        .collect();
    narrowed.len() < premises.len() && holds(&narrowed, statement)
}

/// Whether the statement follows from the premises by the arithmetic, or by splitting on a
/// conditional the arithmetic does not read: each branch assumes its condition and takes its arm.
fn proves(premises: &[Formula], statement: &Formula) -> bool {
    proves_within(premises, statement, 16)
}

fn proves_within(premises: &[Formula], statement: &Formula, budget: usize) -> bool {
    if decided(premises, statement) {
        return true;
    }
    if budget == 0 {
        return false;
    }
    let Some((condition, taken, otherwise)) = split_formula_cond(statement) else {
        return false;
    };
    let mut yes = premises.to_vec();
    yes.push(condition.clone());
    let mut no = premises.to_vec();
    no.push(Formula::Not(condition.boxed()));
    proves_within(&yes, &taken, budget - 1) && proves_within(&no, &otherwise, budget - 1)
}

/// The first conditional in a statement, with the statement rewritten to its two arms.
fn split_formula_cond(statement: &Formula) -> Option<(Formula, Formula, Formula)> {
    match statement {
        Formula::Atom(Atom::Eq(a, b)) => split_pair(a, b, |a, b| Formula::Atom(Atom::Eq(a, b))),
        Formula::Atom(Atom::Lt(a, b)) => split_pair(a, b, |a, b| Formula::Atom(Atom::Lt(a, b))),
        Formula::Atom(Atom::In(a, b)) => split_pair(a, b, |a, b| Formula::Atom(Atom::In(a, b))),
        Formula::Not(inner) => {
            let (condition, inner1, inner2) = split_formula_cond(inner)?;
            Some((
                condition,
                Formula::Not(inner1.boxed()),
                Formula::Not(inner2.boxed()),
            ))
        }
        Formula::And(a, b) => split_logic(a, b, |a, b| Formula::And(a.boxed(), b.boxed())),
        Formula::Or(a, b) => split_logic(a, b, |a, b| Formula::Or(a.boxed(), b.boxed())),
        Formula::Imply(a, b) => split_logic(a, b, |a, b| Formula::Imply(a.boxed(), b.boxed())),
        _ => None,
    }
}

fn split_pair(
    left: &Term,
    right: &Term,
    make: impl Fn(Term, Term) -> Formula,
) -> Option<(Formula, Formula, Formula)> {
    if let Some((condition, a1, a2)) = split_term_cond(left) {
        return Some((condition, make(a1, right.clone()), make(a2, right.clone())));
    }
    let (condition, b1, b2) = split_term_cond(right)?;
    Some((condition, make(left.clone(), b1), make(left.clone(), b2)))
}

fn split_logic(
    left: &Formula,
    right: &Formula,
    make: impl Fn(Formula, Formula) -> Formula,
) -> Option<(Formula, Formula, Formula)> {
    if let Some((condition, a1, a2)) = split_formula_cond(left) {
        return Some((condition, make(a1, right.clone()), make(a2, right.clone())));
    }
    let (condition, b1, b2) = split_formula_cond(right)?;
    Some((condition, make(left.clone(), b1), make(left.clone(), b2)))
}

fn split_term_cond(term: &Term) -> Option<(Formula, Term, Term)> {
    match term {
        Term::Cond(condition, taken, otherwise) => Some((
            (**condition).clone(),
            (**taken).clone(),
            (**otherwise).clone(),
        )),
        Term::Add(a, b) => split_term_pair(a, b, Term::Add),
        Term::Sub(a, b) => split_term_pair(a, b, Term::Sub),
        Term::Mul(a, b) => split_term_pair(a, b, Term::Mul),
        _ => None,
    }
}

fn split_term_pair(
    left: &Term,
    right: &Term,
    make: impl Fn(Box<Term>, Box<Term>) -> Term,
) -> Option<(Formula, Term, Term)> {
    if let Some((condition, a1, a2)) = split_term_cond(left) {
        return Some((
            condition,
            make(a1.boxed(), right.clone().boxed()),
            make(a2.boxed(), right.clone().boxed()),
        ));
    }
    let (condition, b1, b2) = split_term_cond(right)?;
    Some((
        condition,
        make(left.clone().boxed(), b1.boxed()),
        make(left.clone().boxed(), b2.boxed()),
    ))
}

/// The term with each of `bindings` substituted for its name, or `None` for a term that is no integer
/// expression: a measure is a sum, a difference, a product, or a variable.
fn substitute(term: &Term, bindings: &[(&str, Term)]) -> Option<Term> {
    Some(match term {
        Term::Var(name) => match bindings.iter().find(|(held, _)| held == name) {
            Some((_, to)) => to.clone(),
            None => term.clone(),
        },
        Term::Int(_) => term.clone(),
        Term::Add(a, b) => Term::Add(
            substitute(a, bindings)?.boxed(),
            substitute(b, bindings)?.boxed(),
        ),
        Term::Sub(a, b) => Term::Sub(
            substitute(a, bindings)?.boxed(),
            substitute(b, bindings)?.boxed(),
        ),
        Term::Mul(a, b) => Term::Mul(
            substitute(a, bindings)?.boxed(),
            substitute(b, bindings)?.boxed(),
        ),
        Term::Call(name, args) => Term::Call(
            name.clone(),
            args.iter()
                .map(|arg| substitute(arg, bindings))
                .collect::<Option<Vec<_>>>()?,
        ),
        Term::Apply(name, args) => Term::Apply(
            name.clone(),
            args.iter()
                .map(|arg| substitute(arg, bindings))
                .collect::<Option<Vec<_>>>()?,
        ),
        _ => return None,
    })
}

/// The subterms a walk reads: every operand a term carries. A `cond`'s arms are walked by `walk`, and
/// the statement a `the`, a `filter` or an `of_fn` carries is no term this walk finds a call in.
fn children(term: &Term) -> Vec<Term> {
    match term {
        Term::Call(_, args) | Term::Apply(_, args) => args.clone(),
        Term::Add(a, b)
        | Term::Mul(a, b)
        | Term::Sub(a, b)
        | Term::Union(a, b)
        | Term::Inter(a, b)
        | Term::PairSet(a, b)
        | Term::Pair(a, b)
        | Term::Cons(a, b)
        | Term::Append(a, b)
        | Term::Repeat(a, b) => vec![(**a).clone(), (**b).clone()],
        Term::Nth(a, b, fallback) => vec![(**a).clone(), (**b).clone(), (**fallback).clone()],
        Term::Power(inner)
        | Term::Universe(inner)
        | Term::SUnion(inner)
        | Term::Product(inner)
        | Term::Length(inner) => vec![(**inner).clone()],
        Term::Comprehend(bind) => vec![bind.set.clone()],
        Term::Gfold(carrier, op, identity, sequence) => vec![
            (**carrier).clone(),
            (**op).clone(),
            (**identity).clone(),
            (**sequence).clone(),
        ],
        Term::Powers(carrier, op, identity, head, count) => vec![
            (**carrier).clone(),
            (**op).clone(),
            (**identity).clone(),
            (**head).clone(),
            (**count).clone(),
        ],
        Term::OfFn(count, _) => vec![(**count).clone()],
        Term::Filter(sequence, _) => vec![(**sequence).clone()],
        Term::Fold(sequence, identity, bind) => {
            vec![
                (**sequence).clone(),
                (**identity).clone(),
                (*bind.body).clone(),
            ]
        }
        Term::Match(scrutinee, arms) => std::iter::once((**scrutinee).clone())
            .chain(arms.iter().map(|arm| (*arm.term).clone()))
            .collect(),
        Term::Let(bind) => vec![(*bind.value).clone(), (*bind.body).clone()],
        Term::The(_, fallback) => vec![(**fallback).clone()],
        Term::Cond(..) => Vec::new(),
        Term::Var(_)
        | Term::Int(_)
        | Term::Rat(_)
        | Term::Imag(_)
        | Term::Ints
        | Term::Rats
        | Term::Reals
        | Term::Complexes
        | Term::Any
        | Term::Opaque(_)
        | Term::Empty
        | Term::Seq(_)
        | Term::Nil
        | Term::Absurd => Vec::new(),
    }
}

/// Whether a size arm is a `Z` expression whose nonnegativity follows from its equations: literals,
/// fields, calls on its own recursive fields, arithmetic, and conditionals from unfolded definitions,
/// with the arithmetic proving the body at least zero from every own call's nonnegativity.
fn size_arm(
    clauses: &Clauses,
    name: &str,
    constructor: usize,
    arm: &Arm,
    term: &Term,
) -> Result<(), String> {
    validate_size_term(clauses, name, constructor, arm, term)?;
    let mut positions = Positions::default();
    let read = positions.read(term, name);
    let premises = positions.nonnegative();
    let goal = Formula::Not(less(&read, &Term::Int(0)).boxed());
    if proves(&premises, &goal) {
        Ok(())
    } else {
        Err(format!(
            "the kernel cannot prove the body nonnegative from the equations it unfolds and the \
             nonnegativity of its recursive calls: the missing fact is `0 <= {term}`"
        ))
    }
}

fn validate_size_term(
    clauses: &Clauses,
    name: &str,
    constructor: usize,
    arm: &Arm,
    term: &Term,
) -> Result<(), String> {
    match term {
        Term::Int(_) | Term::Var(_) => Ok(()),
        Term::Add(left, right) | Term::Sub(left, right) | Term::Mul(left, right) => {
            validate_size_term(clauses, name, constructor, arm, left)?;
            validate_size_term(clauses, name, constructor, arm, right)
        }
        Term::Call(called, args) if called == name => {
            let [Term::Var(binder)] = args.as_slice() else {
                return Err(format!(
                    "its call `{term}` is no call on one of the arm's fields"
                ));
            };
            let position = arm
                .patterns
                .iter()
                .position(|pattern| pattern.contains_binder(binder));
            if position.is_none_or(|position| !clauses.recurs(constructor, position)) {
                return Err(format!(
                    "its call `{term}` is on `{binder}`, which is no recursive field of the arm"
                ));
            }
            Ok(())
        }
        Term::Cond(condition, taken, otherwise) => {
            validate_size_formula(clauses, name, constructor, arm, condition)?;
            validate_size_term(clauses, name, constructor, arm, taken)?;
            validate_size_term(clauses, name, constructor, arm, otherwise)
        }
        Term::Match(..) => Err(format!(
            "its body `{term}` is no integer expression built from literals, fields, its own calls, \
             arithmetic, and conditionals"
        )),
        Term::Call(called, _) | Term::Apply(called, _) => Err(format!(
            "its body reads `{called}`, whose equations do not make its value a nonnegative integer"
        )),
        _ => Err(format!(
            "its body `{term}` is no integer expression built from literals, fields, its own calls, \
             arithmetic, and conditionals"
        )),
    }
}

fn validate_size_formula(
    clauses: &Clauses,
    name: &str,
    constructor: usize,
    arm: &Arm,
    formula: &Formula,
) -> Result<(), String> {
    match formula {
        Formula::Atom(Atom::Eq(left, right)) | Formula::Atom(Atom::Lt(left, right)) => {
            validate_size_term(clauses, name, constructor, arm, left)?;
            validate_size_term(clauses, name, constructor, arm, right)
        }
        Formula::Not(inner) => validate_size_formula(clauses, name, constructor, arm, inner),
        Formula::And(left, right) | Formula::Or(left, right) | Formula::Imply(left, right) => {
            validate_size_formula(clauses, name, constructor, arm, left)?;
            validate_size_formula(clauses, name, constructor, arm, right)
        }
        other => Err(format!(
            "its condition `{other}` is no arithmetic condition the kernel decides"
        )),
    }
}

/// Whether the field at `position` of the clause at `constructor` is one a recursive call descends:
/// the matched sort itself, or a sort mutually recursive with it.
fn recurses(clauses: &Clauses, datatypes: &Datatypes, constructor: usize, position: usize) -> bool {
    match clauses {
        Clauses::Declared(data) => {
            let field = &data.constructors[constructor].fields[position];
            field.recurs(data)
                || field.container_occurrence(data, datatypes.all()).is_some()
                || datatypes.mutual_field(data, field)
        }
        _ => clauses.recurs(constructor, position),
    }
}

/// The fields of the clause at `constructor`, split into the ones the match recurses into and the
/// rest, in the declaration's order.
fn split_fields(
    clauses: &Clauses,
    datatypes: &Datatypes,
    constructor: usize,
) -> (Vec<usize>, Vec<usize>) {
    let clause = clauses.clause(constructor);
    let (mut recursive, mut payload) = (Vec::new(), Vec::new());
    for position in 0..clause.fields.len() {
        if recurses(clauses, datatypes, constructor, position) {
            recursive.push(position);
        } else {
            payload.push(position);
        }
    }
    (recursive, payload)
}

/// The sentence the two refusals share: which fields of the matched clause a recursive call may take.
fn recursion(clauses: &Clauses, datatypes: &Datatypes, constructor: usize, arm: &Arm) -> String {
    let clause = clauses.clause(constructor);
    let (recursive, _) = split_fields(clauses, datatypes, constructor);
    let names: Vec<String> = recursive
        .iter()
        .map(|position| match &arm.patterns[*position] {
            Pattern::Name(name) => name.clone(),
            other => other.text(),
        })
        .collect();
    match names.len() {
        0 => format!("{} has no recursive field", clause.name),
        1 => format!("{}'s recursive field is {}", clause.name, names[0]),
        _ => format!(
            "{}'s recursive fields are {}",
            clause.name,
            names.join(" and ")
        ),
    }
}

/// Every call to the definition in the arm is on a field of the matched value, or below its measure.
fn check_arm(
    function: &Function,
    clauses: &Clauses,
    constructor: usize,
    arm: &Arm,
    functions: &Functions,
    datatypes: &Datatypes,
    peers: &BTreeMap<Name, Function>,
) -> Result<(), String> {
    let name = function.name.as_str();
    let arity = function.params.len();
    let matched = function
        .matched_position()
        .expect("a definition the caller matched a parameter of positions that parameter");
    let clause = clauses.clause(constructor);
    let recursive_binders = recursive_binders(clauses, datatypes, constructor, &arm.patterns);
    let recursed = |binder: &str| recursive_binders.contains(binder);
    let nested: BTreeSet<Name> = match clauses {
        Clauses::Declared(data) => data.constructors[constructor]
            .fields
            .iter()
            .enumerate()
            .filter_map(|(position, field)| {
                field
                    .container_occurrence(data, datatypes.all())
                    .and_then(|_| {
                        arm.patterns
                            .get(position)
                            .and_then(|pattern| match pattern {
                                Pattern::Name(name) => Some(name.clone()),
                                _ => None,
                            })
                    })
            })
            .collect(),
        _ => BTreeSet::new(),
    };
    let nested_refs: BTreeSet<&str> = nested.iter().map(String::as_str).collect();
    let mut entries = BTreeSet::new();
    match &arm.body {
        Body::Term(body) => {
            collect_fold_entries(body, &nested_refs, &mut entries);
            let mut known = BTreeMap::new();
            known.insert(function.matched.clone(), clauses.clone());
            let bindings = crate::env::pattern::bindings_of_arm(
                datatypes,
                clauses,
                &arm.constructor,
                &arm.patterns,
            )
            .unwrap_or_default();
            for (binder, sort_name) in bindings {
                if recursive_binders.contains(&binder)
                    && let Some(held) = datatypes.clauses(&sort_name)
                {
                    known.insert(binder, held);
                }
            }
            collect_match_binders(body, &known, &mut entries, datatypes);
        }
        Body::Formula(_) => {}
    };
    let recursed = |binder: &str| recursed(binder) || entries.contains(binder);
    let mut visit = |held: &Term| -> Result<Term, String> {
        match held {
            Term::Call(called, args) if called == name => {
                if args.len() != arity {
                    return Err(format!(
                        "{name} takes {arity} argument(s), and `{held}` supplies {}",
                        args.len()
                    ));
                }
                // A definition that states a measure is justified by it, and `decrease` is where the
                // call is checked: the structural reading of the arm is not its.
                if function.decreasing.is_some() {
                    return Ok(held.clone());
                }
                let argument = &args[matched];
                if let Term::Var(binder) = argument
                    && recursed(binder)
                {
                    return Ok(held.clone());
                }
                let what = match argument {
                    Term::Var(binder) => match arm
                        .patterns
                        .iter()
                        .zip(&clause.fields)
                        .position(|(pattern, _)| pattern.contains_binder(binder))
                    {
                        Some(position) => format!(
                            "`{binder}` is {}'s field of sort {}, and",
                            clause.name,
                            clause.fields[position].text()
                        ),
                        None => "the call's argument is no field the arm binds, and".to_owned(),
                    },
                    Term::Call(built, _)
                        if (0..clauses.count()).any(|index| clauses.term_name(index) == *built) =>
                    {
                        format!("`{built}` is a term this arm builds, and")
                    }
                    _ => "the call's argument is no field the arm binds, and".to_owned(),
                };
                Err(format!(
                    "{name}'s call `{held}` is not on a field of {}: {what} {}",
                    clauses.name(),
                    recursion(clauses, datatypes, constructor, arm)
                ))
            }
            Term::Call(called, args) if peers.contains_key(called) => {
                let peer = &peers[called];
                if args.len() != peer.params.len() {
                    return Err(format!(
                        "{name}'s call `{held}` names {called}, which takes {} argument(s), and the call \
                         supplies {}",
                        peer.params.len(),
                        args.len()
                    ));
                }
                if function.decreasing.is_some() {
                    return Ok(held.clone());
                }
                let Some(position) = peer.matched_position() else {
                    return Ok(held.clone());
                };
                if let Term::Var(binder) = &args[position]
                    && recursed(binder)
                {
                    return Ok(held.clone());
                }
                Err(format!(
                    "{name}'s mutual call `{held}` is not on a field of {}: a mutual call descends \
                     {called}'s matched field, and {} is not one; {}",
                    clauses.name(),
                    args.get(position)
                        .map(ToString::to_string)
                        .unwrap_or_default(),
                    recursion(clauses, datatypes, constructor, arm)
                ))
            }
            Term::Var(called)
                if called == name || functions.contains(called) || peers.contains_key(called) =>
            {
                Err(format!(
                    "{called} is a definition, so it is applied to its arguments and never named alone"
                ))
            }
            _ => Ok(held.clone()),
        }
    };
    match &arm.body {
        Body::Term(body) => {
            rebuild(body, &mut visit)?;
        }
        Body::Formula(body) => walk_formula(body, &mut visit)?,
    }
    Ok(())
}

/// Every term a statement holds, rebuilt by `transform`: the walk a check over an arm's statement is.
/// A term a statement mentions carries its own statements, so `rebuild` reaches those too.
fn walk_formula(
    formula: &Formula,
    transform: &mut dyn FnMut(&Term) -> Result<Term, String>,
) -> Result<(), String> {
    match formula {
        Formula::Atom(atom) => {
            walk_atom(atom, transform)?;
        }
        Formula::Not(inner) => walk_formula(inner, transform)?,
        Formula::And(a, b) | Formula::Or(a, b) | Formula::Imply(a, b) => {
            walk_formula(a, transform)?;
            walk_formula(b, transform)?;
        }
        Formula::All(bind) | Formula::Some(bind) => {
            rebuild(&bind.set, transform)?;
            walk_formula(&bind.body, transform)?;
        }
        Formula::Let(bind) => {
            rebuild(&bind.value, transform)?;
            walk_formula(&bind.body, transform)?;
        }
    }
    Ok(())
}

fn walk_atom(
    atom: &Atom,
    transform: &mut dyn FnMut(&Term) -> Result<Term, String>,
) -> Result<(), String> {
    match atom {
        Atom::Eq(a, b) | Atom::Lt(a, b) | Atom::In(a, b) => {
            rebuild(a, transform)?;
            rebuild(b, transform)?;
        }
        Atom::Call(name, args) => {
            // A statement's call is a term at no sort, and a defined predicate's recursive call is
            // written as one: the walk reads it as the call it is, so the check reaches it.
            transform(&Term::Call(name.clone(), args.clone()))?;
            for argument in args {
                rebuild(argument, transform)?;
            }
        }
        Atom::Falsum => {}
    }
    Ok(())
}

/// The term with every subterm rebuilt by `transform`, bottom-up, and every term a statement it holds
/// rebuilt too: the one traversal a walk over a term reads. A node `transform` returns is not walked
/// again, so a rewrite that builds a strictly smaller term terminates.
fn rebuild(
    term: &Term,
    transform: &mut dyn FnMut(&Term) -> Result<Term, String>,
) -> Result<Term, String> {
    let built = match term {
        Term::Call(name, args) => Term::Call(name.clone(), rebuilt(args, transform)?),
        Term::Apply(name, args) => Term::Apply(name.clone(), rebuilt(args, transform)?),
        Term::Add(left, right) => Term::Add(
            rebuild(left, transform)?.boxed(),
            rebuild(right, transform)?.boxed(),
        ),
        Term::Mul(left, right) => Term::Mul(
            rebuild(left, transform)?.boxed(),
            rebuild(right, transform)?.boxed(),
        ),
        Term::Sub(left, right) => Term::Sub(
            rebuild(left, transform)?.boxed(),
            rebuild(right, transform)?.boxed(),
        ),
        Term::Union(left, right) => Term::Union(
            rebuild(left, transform)?.boxed(),
            rebuild(right, transform)?.boxed(),
        ),
        Term::Inter(left, right) => Term::Inter(
            rebuild(left, transform)?.boxed(),
            rebuild(right, transform)?.boxed(),
        ),
        Term::Power(inner) => Term::Power(rebuild(inner, transform)?.boxed()),
        Term::Universe(inner) => Term::Universe(rebuild(inner, transform)?.boxed()),
        Term::SUnion(inner) => Term::SUnion(rebuild(inner, transform)?.boxed()),
        Term::PairSet(left, right) => Term::PairSet(
            rebuild(left, transform)?.boxed(),
            rebuild(right, transform)?.boxed(),
        ),
        Term::Pair(left, right) => Term::Pair(
            rebuild(left, transform)?.boxed(),
            rebuild(right, transform)?.boxed(),
        ),
        Term::Comprehend(bind) => Term::Comprehend(Box::new(rebuilt_bind(bind, transform)?)),
        Term::Cons(head, tail) => Term::Cons(
            rebuild(head, transform)?.boxed(),
            rebuild(tail, transform)?.boxed(),
        ),
        Term::Nth(list, index, fallback) => Term::Nth(
            rebuild(list, transform)?.boxed(),
            rebuild(index, transform)?.boxed(),
            rebuild(fallback, transform)?.boxed(),
        ),
        Term::Append(left, right) => Term::Append(
            rebuild(left, transform)?.boxed(),
            rebuild(right, transform)?.boxed(),
        ),
        Term::Repeat(head, count) => Term::Repeat(
            rebuild(head, transform)?.boxed(),
            rebuild(count, transform)?.boxed(),
        ),
        Term::Gfold(carrier, op, identity, sequence) => Term::Gfold(
            rebuild(carrier, transform)?.boxed(),
            rebuild(op, transform)?.boxed(),
            rebuild(identity, transform)?.boxed(),
            rebuild(sequence, transform)?.boxed(),
        ),
        Term::Powers(carrier, op, identity, head, count) => Term::Powers(
            rebuild(carrier, transform)?.boxed(),
            rebuild(op, transform)?.boxed(),
            rebuild(identity, transform)?.boxed(),
            rebuild(head, transform)?.boxed(),
            rebuild(count, transform)?.boxed(),
        ),
        Term::OfFn(count, index) => Term::OfFn(
            rebuild(count, transform)?.boxed(),
            Box::new(TBind {
                var: index.var.clone(),
                body: rebuild(&index.body, transform)?.boxed(),
            }),
        ),
        Term::Filter(sequence, entry) => Term::Filter(
            rebuild(sequence, transform)?.boxed(),
            Box::new(FBind {
                var: entry.var.clone(),
                body: rebuilt_formula(&entry.body, transform)?.boxed(),
            }),
        ),
        Term::The(described, fallback) => Term::The(
            Box::new(FBind {
                var: described.var.clone(),
                body: rebuilt_formula(&described.body, transform)?.boxed(),
            }),
            rebuild(fallback, transform)?.boxed(),
        ),
        Term::Cond(condition, first, second) => Term::Cond(
            rebuilt_formula(condition, transform)?.boxed(),
            rebuild(first, transform)?.boxed(),
            rebuild(second, transform)?.boxed(),
        ),
        Term::Fold(sequence, identity, bind) => Term::Fold(
            rebuild(sequence, transform)?.boxed(),
            rebuild(identity, transform)?.boxed(),
            Box::new(FoldBind {
                entry: bind.entry.clone(),
                acc: bind.acc.clone(),
                body: rebuild(&bind.body, transform)?.boxed(),
            }),
        ),
        Term::Match(scrutinee, arms) => Term::Match(
            rebuild(scrutinee, transform)?.boxed(),
            arms.iter()
                .map(|arm| {
                    Ok(MatchArm {
                        constructor: arm.constructor.clone(),
                        patterns: arm.patterns.clone(),
                        binders: arm.binders.clone(),
                        term: rebuild(&arm.term, transform)?.boxed(),
                    })
                })
                .collect::<Result<Vec<_>, String>>()?,
        ),
        Term::Let(bind) => Term::Let(Box::new(TermLet {
            pattern: bind.pattern.clone(),
            value: rebuild(&bind.value, transform)?.boxed(),
            body: rebuild(&bind.body, transform)?.boxed(),
        })),
        Term::Product(inner) => Term::Product(rebuild(inner, transform)?.boxed()),
        Term::Length(inner) => Term::Length(rebuild(inner, transform)?.boxed()),
        Term::Var(_)
        | Term::Int(_)
        | Term::Rat(_)
        | Term::Imag(_)
        | Term::Ints
        | Term::Rats
        | Term::Reals
        | Term::Complexes
        | Term::Any
        | Term::Opaque(_)
        | Term::Empty
        | Term::Seq(_)
        | Term::Nil
        | Term::Absurd => term.clone(),
    };
    transform(&built)
}

/// The arm binders a nested `match` introduces over a recursive field of the arm: a recursive call
/// on one of them descends that field, as a call on the outer arm's recursive binder does. A match
/// on any other scrutinee introduces no recursive binder.
fn recursive_binders(
    clauses: &Clauses,
    datatypes: &Datatypes,
    constructor: usize,
    patterns: &[Pattern],
) -> BTreeSet<Name> {
    let (recursive, _) = split_fields(clauses, datatypes, constructor);
    let mut into = BTreeSet::new();
    for position in recursive {
        let Some(pattern) = patterns.get(position) else {
            continue;
        };
        if let Clauses::Declared(data) = clauses {
            let field = &data.constructors[constructor].fields[position];
            if let Some(nesting) = field
                .recursion_with(data, datatypes.all())
                .filter(|nesting| nesting.has_container())
            {
                occurrence_pattern_binders(datatypes, pattern, &nesting.root, &mut into);
                continue;
            }
        }
        for binder in pattern.binders() {
            into.insert(binder);
        }
    }
    into
}

/// The binders of a nested pattern that sit at a container's recursive parameter positions: in
/// `node(two(ts, a))` the `Tree(A)` field's occurrence is `ts`, and a recursive call descends it,
/// while the fixed payload `a` is no recursive binder.
fn occurrence_pattern_binders(
    datatypes: &Datatypes,
    pattern: &Pattern,
    node: &Nest,
    into: &mut BTreeSet<Name>,
) {
    match node {
        Nest::Leaf { .. } => {
            for binder in pattern.binders() {
                into.insert(binder);
            }
        }
        Nest::Seq { inner, .. } => {
            if let Pattern::Ctor(name, fields) = pattern
                && name == "cons"
                && fields.len() == 2
            {
                occurrence_pattern_binders(datatypes, &fields[0], inner, into);
                occurrence_pattern_binders(datatypes, &fields[1], node, into);
            }
        }
        Nest::Container {
            sort: SortName::Applied(container_name, _),
            positions,
        } => {
            let Pattern::Ctor(name, fields) = pattern else {
                return;
            };
            let Some(declaration) = datatypes.sort(container_name) else {
                return;
            };
            let Some(constructor) = declaration
                .constructors
                .iter()
                .find(|constructor| constructor.name == *name)
            else {
                return;
            };
            for (recursive_position, child) in positions {
                for (index, field) in constructor.fields.iter().enumerate() {
                    if field.payload(declaration) == Some(*recursive_position)
                        && let Some(subpattern) = fields.get(index)
                    {
                        occurrence_pattern_binders(datatypes, subpattern, child, into);
                    }
                }
            }
        }
        Nest::Container { .. } => {}
    }
}

fn collect_match_binders(
    term: &Term,
    known: &BTreeMap<Name, Clauses>,
    into: &mut BTreeSet<Name>,
    datatypes: &Datatypes,
) {
    if let Term::Match(scrutinee, arms) = term {
        let scrutinee_clauses = match scrutinee.as_ref() {
            Term::Var(name) => known.get(name).cloned(),
            _ => None,
        };
        if let Some(clauses) = scrutinee_clauses {
            for arm in arms {
                let mut deeper = known.clone();
                if let Some(constructor) = clauses.position(&arm.constructor) {
                    let recursive =
                        recursive_binders(&clauses, datatypes, constructor, &arm.patterns);
                    let bindings = crate::env::pattern::bindings_of_arm(
                        datatypes,
                        &clauses,
                        &arm.constructor,
                        &arm.patterns,
                    )
                    .unwrap_or_default();
                    for (binder, sort_name) in bindings {
                        if recursive.contains(&binder) {
                            into.insert(binder.clone());
                            if let Some(held) = datatypes.clauses(&sort_name) {
                                deeper.insert(binder, held);
                            }
                        }
                    }
                }
                collect_match_binders(&arm.term, &deeper, into, datatypes);
            }
        } else {
            collect_match_binders(scrutinee, known, into, datatypes);
            for arm in arms {
                collect_match_binders(&arm.term, known, into, datatypes);
            }
        }
        return;
    }
    for child in children(term) {
        collect_match_binders(&child, known, into, datatypes);
    }
}

/// The entry binders of folds over a nested recursive field of the matched arm: a recursive call on
/// one of them descends the container field's entries.
fn collect_fold_entries(term: &Term, nested: &BTreeSet<&str>, into: &mut BTreeSet<Name>) {
    if let Term::Fold(sequence, _, bind) = term
        && let Term::Var(field) = sequence.as_ref()
        && nested.contains(field.as_str())
    {
        into.insert(bind.entry.clone());
    }
    for child in children(term) {
        collect_fold_entries(&child, nested, into);
    }
}

fn rebuilt(
    items: &[Term],
    transform: &mut dyn FnMut(&Term) -> Result<Term, String>,
) -> Result<Vec<Term>, String> {
    let mut rebuilt = Vec::with_capacity(items.len());
    for item in items {
        rebuilt.push(rebuild(item, transform)?);
    }
    Ok(rebuilt)
}

fn rebuilt_bind(
    bind: &Bind,
    transform: &mut dyn FnMut(&Term) -> Result<Term, String>,
) -> Result<Bind, String> {
    Ok(Bind {
        var: bind.var.clone(),
        set: rebuild(&bind.set, transform)?,
        body: rebuilt_formula(&bind.body, transform)?.boxed(),
    })
}

fn rebuilt_formula(
    formula: &Formula,
    transform: &mut dyn FnMut(&Term) -> Result<Term, String>,
) -> Result<Formula, String> {
    Ok(match formula {
        Formula::Atom(atom) => Formula::Atom(rebuilt_atom(atom, transform)?),
        Formula::Not(inner) => Formula::Not(rebuilt_formula(inner, transform)?.boxed()),
        Formula::And(left, right) => Formula::And(
            rebuilt_formula(left, transform)?.boxed(),
            rebuilt_formula(right, transform)?.boxed(),
        ),
        Formula::Or(left, right) => Formula::Or(
            rebuilt_formula(left, transform)?.boxed(),
            rebuilt_formula(right, transform)?.boxed(),
        ),
        Formula::Imply(left, right) => Formula::Imply(
            rebuilt_formula(left, transform)?.boxed(),
            rebuilt_formula(right, transform)?.boxed(),
        ),
        Formula::All(bind) => Formula::All(rebuilt_bind(bind, transform)?),
        Formula::Some(bind) => Formula::Some(rebuilt_bind(bind, transform)?),
        Formula::Let(bind) => Formula::Let(Box::new(FormulaLet {
            pattern: bind.pattern.clone(),
            value: rebuild(&bind.value, transform)?.boxed(),
            body: rebuilt_formula(&bind.body, transform)?.boxed(),
        })),
    })
}

fn rebuilt_atom(
    atom: &Atom,
    transform: &mut dyn FnMut(&Term) -> Result<Term, String>,
) -> Result<Atom, String> {
    Ok(match atom {
        Atom::Eq(left, right) => Atom::Eq(rebuild(left, transform)?, rebuild(right, transform)?),
        Atom::Lt(left, right) => Atom::Lt(rebuild(left, transform)?, rebuild(right, transform)?),
        Atom::In(left, right) => Atom::In(rebuild(left, transform)?, rebuild(right, transform)?),
        Atom::Call(name, args) => Atom::Call(name.clone(), rebuilt(args, transform)?),
        Atom::Falsum => Atom::Falsum,
    })
}

#[cfg(test)]
mod tests {
    use ast::{Atom, Decl, Formula, Term};

    use crate::check;
    use crate::env::{Env, Quiet};
    use crate::sort::Sorts;

    const LIST: &str = "\
data List(A) = nil | cons(A, List(A))

def Length(l : List) : Int =
  match l with
  | nil => 0
  | cons(x, xs) => 1 + Length(xs)
";

    /// The two-argument shape: the second parameter is the nil arm's term and is carried through the
    /// step, so the rewrite has to supply both parameters and not the fields alone.
    const APPEND: &str = "\
data List(A) = nil | cons(A, List(A))

def Append(l : List, m : List) : List =
  match l with
  | nil => m
  | cons(x, xs) => List_cons(x, Append(xs, m))
";

    /// A definition whose step calls another definition, which is no recursive call: `Reverse`'s
    /// recursion is on the tail and `Append` is total where it stands.
    const REVERSE: &str = "\
data List(A) = nil | cons(A, List(A))

def Append(l : List, m : List) : List =
  match l with
  | nil => m
  | cons(x, xs) => List_cons(x, Append(xs, m))

def Reverse(l : List) : List =
  match l with
  | nil => List_nil
  | cons(x, xs) => Append(Reverse(xs), List_cons(x, List_nil))
";

    /// A definition that writes no result sort: its arms are statements, and its equations rewrite a
    /// statement rather than a term.
    const MAP: &str = "\
data List(A) = nil | cons(A, List(A))

def Map(R/2, l : List, m : List) =
  match l with
  | nil => m = List_nil
  | cons(x, xs) => some y in A: some ys in List(A): R(x, y) && Map(R, xs, ys) && m = List_cons(y, ys)
";

    /// The declarations checked the way a replay checks them: the sort registered first, then the
    /// definition through the gate both backends read.
    fn env(text: &str) -> Env {
        let declarations = parse::parse_file(text).expect("the test text parses");
        let mut env = Env::default();
        for declaration in &declarations {
            if let Decl::Data(data) = declaration {
                env.declare_datatype(data).expect("the sort is declared");
            }
        }
        let mut sorts = Sorts::default();
        for declaration in &declarations {
            if let Decl::Function(function) = declaration {
                check::declare_function(&mut env, function, &mut sorts, &mut Quiet)
                    .expect("the definition is declared");
            }
        }
        env
    }

    fn refusal(text: &str) -> String {
        let declarations = parse::parse_file(text).expect("the test text parses");
        let mut env = Env::default();
        for declaration in &declarations {
            if let Decl::Data(data) = declaration {
                env.declare_datatype(data).expect("the sort is declared");
            }
        }
        let mut sorts = Sorts::default();
        let mut reason = None;
        for declaration in &declarations {
            if let Decl::Function(function) = declaration {
                reason = check::declare_function(&mut env, function, &mut sorts, &mut Quiet).err();
            }
        }
        reason.expect("the definition is refused")
    }

    fn call(name: &str, args: Vec<Term>) -> Term {
        Term::Call(name.to_owned(), args)
    }

    fn var(name: &str) -> Term {
        Term::Var(name.to_owned())
    }

    /// The equations are the two arms, and each holds by reduction: `Length(List_cons(x, xs))` is the
    /// cons's term with the tail's length still written, since `xs` is no constructor application.
    #[test]
    fn the_equations_reduce_by_the_arms() {
        let env = env(LIST);
        assert_eq!(
            env.normalize_term(&call("Length", vec![var("List_nil")]))
                .expect("the term reduces"),
            Term::Int(0)
        );
        assert_eq!(
            env.normalize_term(&call(
                "Length",
                vec![call("List_cons", vec![var("x"), var("xs")])]
            ))
            .expect("the term reduces"),
            Term::Add(
                Term::Int(1).boxed(),
                call("Length", vec![var("xs")]).boxed()
            )
        );
        // An open value is no reduction: the definition stays written.
        assert_eq!(
            env.normalize_term(&call("Length", vec![var("l")]))
                .expect("the term reduces"),
            call("Length", vec![var("l")])
        );
    }

    /// The equation the definition states and the one the rewrite reads are one list, read off the
    /// declaration the `match` names.
    #[test]
    fn the_equations_are_the_arms_in_the_declaration_s_order() {
        let declarations = parse::parse_file(LIST).expect("the test text parses");
        let Decl::Data(data) = &declarations[0] else {
            panic!("a declaration")
        };
        let Decl::Function(function) = &declarations[1] else {
            panic!("a definition")
        };
        let equations = function.clone().equations(&ast::Clauses::declared(data));
        assert_eq!(equations.len(), 2);
        assert_eq!(equations[0].constructor, 0);
        assert_eq!(
            equations[0].left.to_string(),
            "List_nil",
            "a constructor of no field is the name alone"
        );
        assert_eq!(equations[0].right.to_string(), "0");
        assert_eq!(equations[1].constructor, 1);
        assert_eq!(equations[1].left.to_string(), "List_cons(x, xs)");
        assert_eq!(equations[1].right.to_string(), "1 + Length(xs)");
    }

    /// A recursive call on a term the arm builds, on the matched value itself, or on a field of
    /// another sort is refused at the declaration, naming the call and the field.
    #[test]
    fn a_recursion_that_is_not_on_a_field_is_refused() {
        let built = refusal(
            "data List(A) = nil | cons(A, List(A))\n\ndef F(l : List) : Int =\n  match l with\n  | nil => 0\n  | cons(x, xs) => F(List_cons(x, xs))\n",
        );
        assert!(
            built.contains("F's call `F(List_cons(x, xs))` is not on a field of List")
                && built.contains("cons's recursive field is xs"),
            "{built}"
        );
        let whole = refusal(
            "data List(A) = nil | cons(A, List(A))\n\ndef F(l : List) : Int =\n  match l with\n  | nil => 0\n  | cons(x, xs) => F(l)\n",
        );
        assert!(
            whole.contains("F's call `F(l)` is not on a field of List")
                && whole.contains("cons's recursive field is xs"),
            "{whole}"
        );
        let payload = refusal(
            "data List(A) = nil | cons(A, List(A))\n\ndef F(l : List) : Int =\n  match l with\n  | nil => 0\n  | cons(x, xs) => F(x)\n",
        );
        assert!(
            payload.contains("`x` is cons's field of sort A")
                && payload.contains("cons's recursive field is xs"),
            "{payload}"
        );
    }

    /// A definition's parameter is in scope in every arm, so the arm's term is the parameter wherever
    /// the rewrite has no field to supply: `Append`'s nil arm is its second argument, and the rewrite
    /// reads it off the application rather than leaving the parameter's own name behind.
    #[test]
    fn an_arm_reads_the_parameters_the_application_supplies() {
        let env = env(APPEND);
        assert_eq!(
            env.normalize_term(&call("Append", vec![var("List_nil"), var("m")]))
                .expect("the term reduces"),
            var("m")
        );
        assert_eq!(
            env.normalize_term(&call("Append", vec![var("List_nil"), var("List_nil")]))
                .expect("the term reduces"),
            var("List_nil")
        );
        assert_eq!(
            env.normalize_term(&call(
                "Append",
                vec![call("List_cons", vec![var("x"), var("xs")]), var("m")]
            ))
            .expect("the term reduces"),
            call(
                "List_cons",
                vec![var("x"), call("Append", vec![var("xs"), var("m")])]
            )
        );
    }

    /// An application of the definition supplies one argument per parameter, and the matched one is
    /// the argument at the parameter the `match` names.
    #[test]
    fn an_application_supplies_every_parameter() {
        let short = refusal(
            "data List(A) = nil | cons(A, List(A))\n\ndef Append(l : List, m : List) : List =\n  match l with\n  | nil => m\n  | cons(x, xs) => List_cons(x, Append(xs))\n",
        );
        assert!(
            short.contains("Append takes 2 argument(s), and `Append(xs)` supplies 1"),
            "{short}"
        );
    }

    /// A definition calls another definition: the call is total where that definition was declared,
    /// so the refusal a recursive call at a field earns does not reach it, and the other definition's
    /// arm rewrites inside this definition's step.
    #[test]
    fn a_definition_calls_another_definition() {
        let env = env(REVERSE);
        assert_eq!(
            env.normalize_term(&call(
                "Reverse",
                vec![call("List_cons", vec![var("x"), var("List_nil")])]
            ))
            .expect("the term reduces"),
            call("List_cons", vec![var("x"), var("List_nil")])
        );
        assert!(
            env.normalize_term(&call("Append", vec![var("List_nil"), var("m")]))
                .is_ok(),
            "the other definition is a term former"
        );
        let bare = refusal(
            "data List(A) = nil | cons(A, List(A))\n\ndef G(l : List) : Int =\n  match l with\n  | nil => 0\n  | cons(x, xs) => 1\n\ndef F(l : List) : Int =\n  match l with\n  | nil => 0\n  | cons(x, xs) => G\n",
        );
        assert!(
            bare.contains(
                "G is a definition, so it is applied to its arguments and never named alone"
            ),
            "{bare}"
        );
    }

    /// A definition that writes no result sort is a statement's name: its nil arm is the image's own
    /// equation and its cons arm is the existential the recursive statement sits inside, so the two
    /// statements hold by reduction and the emitter writes them as Lean's own `def … : Prop`.
    #[test]
    fn a_defined_predicate_rewrites_its_statement() {
        let env = env(MAP);
        assert_eq!(
            env.normalize(&Formula::Atom(Atom::Call(
                "Map".to_owned(),
                vec![var("R"), var("List_nil"), var("m")]
            )))
            .expect("the statement rewrites"),
            Formula::Atom(Atom::Eq(var("m"), var("List_nil")))
        );
        let cons = env
            .normalize(&Formula::Atom(Atom::Call(
                "Map".to_owned(),
                vec![
                    var("R"),
                    call("List_cons", vec![var("x"), var("xs")]),
                    var("m"),
                ],
            )))
            .expect("the statement rewrites");
        assert!(matches!(cons, Formula::Some(_)), "{cons}");
        assert!(
            cons.to_string().contains("Map(R, xs, ys)"),
            "the step keeps the recursion at the tail: {cons}"
        );
    }

    /// The structural check reads a statement's calls too: a defined predicate's recursive call on a
    /// term the arm builds is refused, with the same sentence a term's arm earns.
    #[test]
    fn a_defined_predicate_s_recursion_is_on_a_field() {
        let built = refusal(
            "data List(A) = nil | cons(A, List(A))\n\ndef Map(R/2, l : List, m : List) =\n  match l with\n  | nil => m = List_nil\n  | cons(x, xs) => some y in A: R(x, y) && Map(R, List_cons(y, xs), m)\n",
        );
        assert!(
            built.contains("Map's call `Map(R, List_cons(y, xs), m)` is not on a field of List")
                && built.contains("cons's recursive field is xs"),
            "{built}"
        );
    }

    /// The declaration's other refusals: an arm count that is not the clause count, an arm whose term
    /// is not at the result sort, and a parameter that declares no sort.
    #[test]
    fn a_definition_is_refused_when_its_arms_do_not_match_the_declaration() {
        let short = refusal(
            "data Nat = zero | succ(Nat)\n\ndef Half(n : Nat) : Int =\n  match n with\n  | zero => 0\n",
        );
        assert!(
            short.contains("Half matches on Nat and writes 1 arm(s)")
                && short.contains("the declaration has 2 clause(s)"),
            "{short}"
        );
        let sorted = refusal(
            "data Nat = zero | succ(Nat)\n\ndef Half(n : Nat) : Int =\n  match n with\n  | zero => 0\n  | succ(m) => m\n",
        );
        assert!(
            sorted.contains("succ's arm is a Nat") && sorted.contains("Half's result is Int"),
            "{sorted}"
        );
        let unsorted = refusal(
            "data Nat = zero | succ(Nat)\n\ndef Half(n) : Int =\n  match n with\n  | zero => 0\n  | succ(m) => Half(m)\n",
        );
        assert!(
            unsorted.contains("n has no sort, and a definition's parameter declares the sort"),
            "{unsorted}"
        );
    }
}
// rebuild marker
