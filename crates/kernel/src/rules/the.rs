//! The description's one law: a formula that holds at one `Int` and at no other names the value it
//! holds at, and the premise states existence and uniqueness together, so the term is a definite
//! description and not a choice. Nothing reduces, so a step that cites no premise learns nothing.

use ast::{FBind, Formula, Name, Term};

use super::{Facts, same};
use crate::subst::{Fresh, canonical_formula, free_vars, substitute};

/// The statement a description's premise states, as the rule writes it in a refusal.
pub const PREMISE: &str = "some lv in Z: P(lv) && (all lv2 in Z: P(lv2) => lv2 = lv)";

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
        if bind.set != Term::Ints {
            return Err(format!(
                "the_intro describes a value of `Z`, and this line's `some` ranges over `{}`",
                bind.set
            ));
        }
        let Formula::And(body, unique) = bind.body.as_ref() else {
            return Err(refused(&format!("`{held}` carries no uniqueness conjunct")));
        };
        let described = FBind {
            var: bind.var.clone(),
            body: body.clone(),
        };
        if canonical_formula(&described.described()) != Formula::Some(bind.clone()) {
            return Err(refused(&format!(
                "`{unique}` is not `all lv2 in Z: P(lv2) => lv2 = lv` at `{body}`"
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

    /// `P(the(lv, P))`: the formula at the value the premise names, with the description written for
    /// the variable the formula binds.
    fn conclusion(&self) -> Formula {
        let described = Term::The(Box::new(FBind {
            var: self.var.clone(),
            body: self.body.clone().boxed(),
        }));
        substitute(&self.body, &self.var, &described, &mut Fresh::default())
    }
}

/// `some lv in Z: P(lv) && (all lv2 in Z: P(lv2) => lv2 = lv)` yields `P(the(lv, P))`: the one value
/// the premise names satisfies the formula the description was read off.
pub fn the_intro(facts: &Facts<'_>, statement: &Formula) -> Result<(), String> {
    let premise = facts.reference(0)?.clone();
    let described = Described::of(facts, &premise)?;
    same(
        facts,
        &described.conclusion(),
        statement,
        "the formula at the one value the description names",
    )
}

#[cfg(test)]
mod tests {
    use ast::{Atom, Bind, FBind, Formula, Rule, Term};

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

    /// `the(lv, P)`.
    fn description(body: Formula) -> Term {
        Term::The(Box::new(FBind {
            var: named("lv"),
            body: body.boxed(),
        }))
    }

    /// `P(the(lv, P))`: the conclusion the law states.
    fn at_the(body: Formula) -> Formula {
        substitute(
            &body,
            "lv",
            &description(body.clone()),
            &mut Fresh::default(),
        )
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

    /// A `some` over a set that is not `Z` describes a value of another sort, and the term is an
    /// `Int`: the rule refuses rather than reading one sort's witness as another's.
    #[test]
    fn a_description_of_another_sort_is_refused() {
        let predicate = Formula::Atom(Atom::Call(named("P"), vec![var("lv")]));
        let refused = proves(
            &[Formula::Some(Bind {
                var: named("lv"),
                set: Term::Rats,
                body: Formula::And(
                    predicate.clone().boxed(),
                    Formula::All(Bind {
                        var: named("lv2"),
                        set: Term::Rats,
                        body: Formula::Imply(
                            predicate.rename("lv", &named("lv2")).boxed(),
                            Formula::Atom(Atom::Eq(var("lv2"), var("lv"))).boxed(),
                        )
                        .boxed(),
                    })
                    .boxed(),
                )
                .boxed(),
            })],
            &at_the(predicate),
        );
        assert!(refused.is_err(), "a rational description is no Int term");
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
