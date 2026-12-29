//! The description's one law: a formula that holds at one element of its binder's sort and at no
//! other names the value it holds at; the premise carries existence and uniqueness together, so the
//! term is a definite description and not a choice, and nothing reduces.

use ast::{FBind, Formula, Name, Term};

use super::{Facts, same};
use crate::subst::{Fresh, canonical_formula, free_vars, substitute};

/// The statement a description's premise states, as the rule writes it in a refusal.
pub const PREMISE: &str = "some lv in S: P(lv) && (all lv2 in S: P(lv2) => lv2 = lv)";

/// The formula a description holds of, and the variable it binds: the premise without the uniqueness
/// conjunct, which the rule has already read off it.
struct Described {
    var: Name,
    body: Formula,
}

impl Described {
    /// The premise read as a description's two halves, or the refusal naming which half is missing.
    fn of(facts: &Facts<'_>, premise: &Formula) -> Result<Described, String> {
        let held = facts.elaborate(premise)?;
        let refused = |why: &str| format!("the_intro reads `{PREMISE}` as its premise, and {why}");
        let Formula::Some(bind) = canonical_formula(&held) else {
            return Err(refused(&format!("this line cites `{held}`")));
        };
        let Formula::And(body, unique) = bind.body.as_ref() else {
            return Err(refused(&format!("`{held}` carries no uniqueness conjunct")));
        };
        let described = FBind {
            var: bind.var.clone(),
            body: body.clone(),
        };
        if canonical_formula(&described.described(&bind.set)) != Formula::Some(bind.clone()) {
            return Err(refused(&format!(
                "`{unique}` is not `all lv2 in {}: P(lv2) => lv2 = lv` at `{body}`",
                bind.set
            )));
        }
        if !free_vars(body).contains(&bind.var) {
            return Err(format!(
                "the_intro describes the one `{}` `{body}` holds of, and `{body}` does not name it",
                bind.var
            ));
        }
        Ok(Described {
            var: bind.var,
            body: body.as_ref().clone(),
        })
    }

    /// `P(the(lv, P, d))`: the formula at the value the premise names, with the description written
    /// for the variable the formula binds and the step's explicit fallback.
    fn conclusion(&self, fallback: &Term) -> Formula {
        let described = Term::The(
            Box::new(FBind {
                var: self.var.clone(),
                body: self.body.clone().boxed(),
            }),
            fallback.clone().boxed(),
        );
        substitute(&self.body, &self.var, &described, &mut Fresh::default())
    }
}

/// `some lv in Z: P(lv) && (all lv2 in Z: P(lv2) => lv2 = lv)` yields `P(the(lv, P, d))`: the one
/// value the premise names satisfies the formula the description was read off, at any explicit
/// fallback the step writes.
pub fn the_intro(facts: &Facts<'_>, statement: &Formula) -> Result<(), String> {
    let premise = facts.reference(0)?.clone();
    let described = Described::of(facts, &premise)?;
    let held = facts.elaborate(statement)?;
    let Some(fallback) = fallback_in_formula(&held, &described) else {
        return Err(format!(
            "the formula at the one value the description names is `{}`, and the step says `{held}`",
            described.conclusion(&Term::Nil)
        ));
    };
    same(
        facts,
        &described.conclusion(&fallback),
        &held,
        "the formula at the one value the description names",
    )
}

fn fallback_in_formula(formula: &Formula, described: &Described) -> Option<Term> {
    match formula {
        Formula::Atom(atom) => match atom {
            ast::Atom::Eq(a, b) | ast::Atom::Lt(a, b) | ast::Atom::In(a, b) => {
                fallback_in_term(a, described).or_else(|| fallback_in_term(b, described))
            }
            ast::Atom::Call(_, args) => {
                args.iter().find_map(|arg| fallback_in_term(arg, described))
            }
            ast::Atom::Falsum => None,
        },
        Formula::Not(inner) => fallback_in_formula(inner, described),
        Formula::And(a, b) | Formula::Or(a, b) | Formula::Imply(a, b) => {
            fallback_in_formula(a, described).or_else(|| fallback_in_formula(b, described))
        }
        Formula::All(bind) | Formula::Some(bind) => fallback_in_term(&bind.set, described)
            .or_else(|| fallback_in_formula(&bind.body, described)),
        Formula::Let(bind) => fallback_in_term(&bind.value, described)
            .or_else(|| fallback_in_formula(&bind.body, described)),
    }
}

fn fallback_in_term(term: &Term, described: &Described) -> Option<Term> {
    match term {
        Term::The(node, fallback) => {
            let body = if node.var == described.var {
                (*node.body).clone()
            } else {
                substitute(
                    &node.body,
                    &node.var,
                    &Term::Var(described.var.clone()),
                    &mut Fresh::default(),
                )
            };
            if canonical_formula(&body) == canonical_formula(&described.body) {
                Some((**fallback).clone())
            } else {
                fallback_in_formula(&node.body, described)
                    .or_else(|| fallback_in_term(fallback, described))
            }
        }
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
        | Term::Absurd => None,
        Term::Call(_, args) | Term::Apply(_, args) => {
            args.iter().find_map(|arg| fallback_in_term(arg, described))
        }
        Term::Add(a, b)
        | Term::Mul(a, b)
        | Term::Union(a, b)
        | Term::Inter(a, b)
        | Term::Sub(a, b)
        | Term::PairSet(a, b)
        | Term::Pair(a, b)
        | Term::Cons(a, b)
        | Term::Append(a, b)
        | Term::Repeat(a, b) => {
            fallback_in_term(a, described).or_else(|| fallback_in_term(b, described))
        }
        Term::Nth(a, b, fallback) => fallback_in_term(a, described)
            .or_else(|| fallback_in_term(b, described))
            .or_else(|| fallback_in_term(fallback, described)),
        Term::Power(inner)
        | Term::Universe(inner)
        | Term::SUnion(inner)
        | Term::Product(inner)
        | Term::Length(inner) => fallback_in_term(inner, described),
        Term::Comprehend(bind) => fallback_in_term(&bind.set, described)
            .or_else(|| fallback_in_formula(&bind.body, described)),
        Term::Gfold(a, b, c, d) => [a, b, c, d]
            .into_iter()
            .find_map(|part| fallback_in_term(part, described)),
        Term::Powers(a, b, c, d, e) => [a, b, c, d, e]
            .into_iter()
            .find_map(|part| fallback_in_term(part, described)),
        Term::OfFn(count, index) => {
            fallback_in_term(count, described).or_else(|| fallback_in_term(&index.body, described))
        }
        Term::Filter(sequence, entry) => fallback_in_term(sequence, described)
            .or_else(|| fallback_in_formula(&entry.body, described)),
        Term::Cond(condition, first, second) => fallback_in_formula(condition, described)
            .or_else(|| fallback_in_term(first, described))
            .or_else(|| fallback_in_term(second, described)),
        Term::Fold(sequence, identity, bind) => fallback_in_term(sequence, described)
            .or_else(|| fallback_in_term(identity, described))
            .or_else(|| fallback_in_term(&bind.body, described)),
        Term::Match(scrutinee, arms) => fallback_in_term(scrutinee, described).or_else(|| {
            arms.iter()
                .find_map(|arm| fallback_in_term(&arm.term, described))
        }),
        Term::Let(bind) => fallback_in_term(&bind.value, described)
            .or_else(|| fallback_in_term(&bind.body, described)),
    }
}

#[cfg(test)]
mod tests {
    use ast::{Atom, Bind, FBind, Formula, Ratio, Rule, Term};

    use crate::env::Env;
    use crate::rules::{Facts, check};
    use crate::sort::{Scope, Sort, Sorts};
    use crate::subst::{Fresh, substitute};

    fn var(name: &str) -> Term {
        Term::Var(name.to_owned())
    }

    fn named(held: &str) -> ast::Name {
        held.to_owned()
    }

    fn scope() -> Scope {
        let mut scope = Scope::default();
        scope.bind(
            "t".to_owned(),
            Sort::Set(Box::new(Sort::Seq(Box::new(Sort::Int)))),
        );
        scope.bind("q".to_owned(), Sort::Int);
        scope
    }

    /// `[q, lv] in t`: a formula the description binds `lv` in.
    fn level() -> Formula {
        Formula::Atom(Atom::In(
            Term::Cons(
                var("q").boxed(),
                Term::Cons(var("lv").boxed(), Term::Nil.boxed()).boxed(),
            ),
            var("t"),
        ))
    }

    /// `the(lv, P, d)`.
    fn description_with(body: Formula, fallback: Term) -> Term {
        Term::The(
            Box::new(FBind {
                var: named("lv"),
                body: body.boxed(),
            }),
            fallback.boxed(),
        )
    }

    /// `P(the(lv, P, d))`: the conclusion the law states.
    fn at_the_with(body: Formula, fallback: Term) -> Formula {
        substitute(
            &body,
            "lv",
            &description_with(body.clone(), fallback),
            &mut Fresh::default(),
        )
    }

    /// `P(the(lv, P, nil))`.
    fn at_the(body: Formula) -> Formula {
        at_the_with(body, Term::Int(0))
    }

    /// `some lv in Z: P(lv) && (all lv2 in Z: P(lv2) => lv2 = lv)` at the body `P`.
    fn unique(body: Formula) -> Formula {
        Formula::Some(Bind {
            var: named("lv"),
            set: Term::Ints,
            body: Formula::And(
                body.clone().boxed(),
                Formula::All(Bind {
                    var: named("lv2"),
                    set: Term::Ints,
                    body: Formula::Imply(
                        body.rename("lv", &named("lv2")).boxed(),
                        Formula::Atom(Atom::Eq(var("lv2"), var("lv"))).boxed(),
                    )
                    .boxed(),
                })
                .boxed(),
            )
            .boxed(),
        })
    }

    fn proves(premises: &[Formula], statement: &Formula) -> Result<(), String> {
        check(
            &Facts::new(
                Rule::TheIntro,
                premises,
                &[],
                &[],
                &Env::default(),
                &scope(),
                &Sorts::default(),
            ),
            statement,
        )
    }

    /// The premise names one value, so the formula holds at the description.
    #[test]
    fn the_description_holds_where_the_premise_does() {
        let held = proves(&[unique(level())], &at_the(level()));
        assert!(held.is_ok(), "the description holds the formula: {held:?}");
    }

    /// Without uniqueness two values satisfy the formula, so no description is the one value the
    /// premise would name and the rule refuses.
    #[test]
    fn a_premise_without_uniqueness_describes_nothing() {
        let existence = level();
        let refused = proves(
            &[Formula::Some(Bind {
                var: named("lv"),
                set: Term::Ints,
                body: existence.clone().boxed(),
            })],
            &at_the(existence),
        );
        assert!(
            refused.is_err(),
            "existence alone leaves the description free"
        );
    }

    /// Without existence the uniqueness conjunct constrains nothing, so there is no value to name.
    #[test]
    fn a_premise_without_existence_describes_nothing() {
        let existence = level();
        let refused = proves(
            &[Formula::All(Bind {
                var: named("lv2"),
                set: Term::Ints,
                body: Formula::Imply(
                    existence.rename("lv", &named("lv2")).boxed(),
                    Formula::Atom(Atom::Eq(var("lv2"), var("lv"))).boxed(),
                )
                .boxed(),
            })],
            &at_the(existence),
        );
        assert!(refused.is_err(), "uniqueness alone names no value");
    }

    /// The premise at one formula and the step at another are two descriptions, so the step states
    /// nothing the premise carries.
    #[test]
    fn a_description_of_another_formula_is_no_conclusion() {
        let other = Formula::Atom(Atom::Lt(var("lv"), var("q")));
        let refused = proves(&[unique(level())], &at_the(other));
        assert!(
            refused.is_err(),
            "another formula's description is another value"
        );
    }

    /// A description at another sort: the binder set fixes the sort, and the term has it.
    #[test]
    fn a_description_at_another_sort_holds() {
        let body = Formula::Atom(Atom::In(var("lv"), Term::Rats));
        let premise = Formula::Some(Bind {
            var: named("lv"),
            set: Term::Rats,
            body: Formula::And(
                body.clone().boxed(),
                Formula::All(Bind {
                    var: named("lv2"),
                    set: Term::Rats,
                    body: Formula::Imply(
                        body.rename("lv", &named("lv2")).boxed(),
                        Formula::Atom(Atom::Eq(var("lv2"), var("lv"))).boxed(),
                    )
                    .boxed(),
                })
                .boxed(),
            )
            .boxed(),
        });
        let held = proves(&[premise], &at_the_with(body, Term::Rat(Ratio::ZERO)));
        assert!(
            held.is_ok(),
            "a rational description holds at its sort: {held:?}"
        );
    }

    /// A formula with no free `lv` describes nothing: uniqueness at a formula no value satisfies is a
    /// premise about no value, so the rule refuses rather than describing one at large.
    #[test]
    fn a_description_of_no_variable_is_refused() {
        let constant = Formula::Atom(Atom::Eq(var("q"), var("q")));
        let refused = proves(&[unique(constant.clone())], &at_the(constant));
        assert!(refused.is_err(), "a constant formula names no value");
    }
}
