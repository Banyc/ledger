//! The rules that read membership: entering and leaving a comprehension, the empty set, and `Z`.

use ast::{Atom, Formula, Term};

use super::{Facts, same};
use crate::subst::{Fresh, substitute};

/// `t in a` and `F(t)` yield `t in {x in a: F(x)}`.
pub fn comprehend_in(facts: &Facts<'_>, statement: &Formula) -> Result<(), String> {
    let Formula::Atom(Atom::In(element, set)) = statement else {
        return Err("comprehend_in concludes `t in {x in a: F}`".to_owned());
    };
    let Term::Comprehend(bind) = set else {
        return Err(format!("comprehend_in needs a comprehension, not `{set}`"));
    };
    let inside = facts.reference(0)?;
    same(
        facts,
        &Formula::Atom(Atom::In(element.clone(), bind.set.clone())),
        inside,
        "the element is in the underlying set",
    )?;
    let mut fresh = Fresh::default();
    let condition = substitute(&bind.body, &bind.var, element, &mut fresh);
    same(facts, &condition, facts.reference(1)?, "the condition")
}

/// `t in {x in a: F(x)}` yields `t in a && F(t)`.
pub fn comprehend_out(facts: &Facts<'_>, statement: &Formula) -> Result<(), String> {
    let fact = facts.reference(0)?;
    let Formula::Atom(Atom::In(element, set)) = fact else {
        return Err(format!("comprehend_out needs `t in {{..}}`, not `{fact}`"));
    };
    let Term::Comprehend(bind) = set else {
        return Err(format!("comprehend_out needs a comprehension, not `{set}`"));
    };
    let mut fresh = Fresh::default();
    let condition = substitute(&bind.body, &bind.var, element, &mut fresh);
    let both = Formula::And(
        Formula::Atom(Atom::In(element.clone(), bind.set.clone())).boxed(),
        condition.boxed(),
    );
    same(
        facts,
        &both,
        statement,
        "the underlying membership and the condition",
    )
}

/// `all x in X: x in A` yields `X in power_set(A)`: a subset is a member of the power set.
pub fn power_set_in(facts: &Facts<'_>, statement: &Formula) -> Result<(), String> {
    let Formula::Atom(Atom::In(element, set)) = statement else {
        return Err("power_set_in concludes `X in power_set(A)`".to_owned());
    };
    let Term::Power(inner) = set else {
        return Err(format!("power_set_in needs a power set, not `{set}`"));
    };
    let Formula::All(bind) = facts.reference(0)? else {
        return Err("power_set_in needs `all x in X: x in A`".to_owned());
    };
    let var = Term::Var(bind.var.clone());
    same(
        facts,
        &Formula::Atom(Atom::In(var.clone(), element.clone())),
        &Formula::Atom(Atom::In(var.clone(), bind.set.clone())),
        "the subset the power set contains",
    )?;
    same(
        facts,
        &Formula::Atom(Atom::In(var, inner.as_ref().clone())),
        &bind.body,
        "every member of the subset is in the power set's base",
    )
}

/// `X in power_set(A)` yields `all x in X: x in A`: a member of the power set is a subset.
pub fn power_set_out(facts: &Facts<'_>, statement: &Formula) -> Result<(), String> {
    let Formula::Atom(Atom::In(element, set)) = facts.reference(0)? else {
        return Err("power_set_out needs `X in power_set(A)`".to_owned());
    };
    let Term::Power(inner) = set else {
        return Err(format!("power_set_out needs a power set, not `{set}`"));
    };
    let Formula::All(bind) = statement else {
        return Err("power_set_out concludes `all x in X: x in A`".to_owned());
    };
    let var = Term::Var(bind.var.clone());
    same(
        facts,
        &Formula::Atom(Atom::In(var.clone(), element.clone())),
        &Formula::Atom(Atom::In(var.clone(), bind.set.clone())),
        "the subset the power set contains",
    )?;
    same(
        facts,
        &Formula::Atom(Atom::In(var, inner.as_ref().clone())),
        &bind.body,
        "every member of the subset is in the power set's base",
    )
}

/// Nothing is an element of `{}`.
pub fn empty_elim(facts: &Facts<'_>, statement: &Formula) -> Result<(), String> {
    let fact = facts.reference(0)?;
    let Formula::Atom(Atom::In(_, set)) = fact else {
        return Err(format!("empty_elim needs a membership, not `{fact}`"));
    };
    if *set != Term::Empty {
        return Err(format!(
            "empty_elim needs a membership in `{{}}`, not `{fact}`"
        ));
    }
    same(facts, &Formula::falsum(), statement, "false")
}

/// Every term is in the set constant of its own sort — `t in Z`, `t in Rat`, `t in Real`,
/// `t in Complex`, `t in Any`, `t in Seq T`, `t in Group` — and in the power set of one, which is
/// the constant of `Set T`. `well_sorted` has unified the element's sort with the constant's.
pub fn z_in(_facts: &Facts<'_>, statement: &Formula) -> Result<(), String> {
    let Formula::Atom(Atom::In(_, set)) = statement else {
        return Err(
            "z_in concludes `t in S`, where `S` is the set constant of `t`'s sort".to_owned(),
        );
    };
    if is_set_constant(set) {
        return Ok(());
    }
    Err("z_in concludes `t in S`, where `S` is the set constant of `t`'s sort".to_owned())
}

/// Whether a term is the set constant a sort names: the constant `is_sort_constant` reads, or the
/// power set of one, since `power_set` of a whole universe is again a whole universe. Any other
/// power set is a proper subset of one, and holds only what the sort does not give away.
fn is_set_constant(term: &Term) -> bool {
    match term {
        Term::Power(inner) => is_set_constant(inner),
        other => is_sort_constant(other),
    }
}

/// Whether a term is the set constant a sort names: the four number sets, `Any`, a sequence sort's
/// own constant, and the constant of a declared opaque sort, as `Rat` names both the sort and its
/// constant.
fn is_sort_constant(term: &Term) -> bool {
    matches!(
        term,
        Term::Ints
            | Term::Rats
            | Term::Reals
            | Term::Complexes
            | Term::Any
            | Term::Seq(_)
            | Term::Opaque(_)
    )
}

#[cfg(test)]
mod tests {
    use ast::{Atom, Bind, Formula, Rule, SortName, Term};

    use crate::env::Env;
    use crate::rules::{Facts, check};
    use crate::sort::{Scope, Sorts};

    fn holds(set: Term) -> Result<(), String> {
        let statement = Formula::Atom(Atom::In(Term::Var("a".to_owned()), set));
        check(
            &Facts::new(
                Rule::ZIn,
                &[],
                &[],
                &[],
                &Env::default(),
                &Scope::default(),
                &Sorts::default(),
            ),
            &statement,
        )
    }

    fn proves(rule: Rule, premises: &[Formula], statement: &Formula) -> Result<(), String> {
        check(
            &Facts::new(
                rule,
                premises,
                &[],
                &[],
                &Env::default(),
                &Scope::default(),
                &Sorts::default(),
            ),
            statement,
        )
    }

    fn var(name: &str) -> Term {
        Term::Var(name.to_owned())
    }

    fn member(element: Term, set: Term) -> Formula {
        Formula::Atom(Atom::In(element, set))
    }

    fn subset(of: Term, base: Term) -> Formula {
        Formula::All(Bind {
            var: "x".to_owned(),
            set: of,
            body: member(var("x"), base).boxed(),
        })
    }

    /// The rule concludes membership in the set constant a sort names, `t in Z`, `t in Rat`,
    /// `t in Real`, `t in Complex`, `t in Any` and `t in Group` alike, and in no other set: not a
    /// variable and not an intersection.
    #[test]
    fn z_in_reaches_the_set_constant_and_no_other_set() {
        for constant in [
            Term::Ints,
            Term::Rats,
            Term::Reals,
            Term::Complexes,
            Term::Any,
            Term::Opaque("Group".to_owned()),
        ] {
            assert!(
                holds(constant.clone()).is_ok(),
                "z_in refused `a in {constant}`"
            );
        }
        for other in [
            Term::Empty,
            Term::Var("Group".to_owned()),
            Term::Inter(Term::Ints.boxed(), Term::Ints.boxed()),
        ] {
            assert!(
                holds(other.clone()).is_err(),
                "z_in concluded `a in {other}`"
            );
        }
    }

    /// `all x in X: x in A` is one direction of `Set.mem_powerset_iff`, and the rule reads the two
    /// terms it names: a subset of another set, and the same set under a different `all` binder, are
    /// not the rule's conclusion.
    #[test]
    fn power_set_in_reads_the_subset_it_concludes() {
        let conclusion = member(var("X"), Term::Power(var("A").boxed()));
        assert!(
            proves(Rule::PowerSetIn, &[subset(var("X"), var("A"))], &conclusion).is_ok(),
            "power_set_in refused `X in power_set(A)`"
        );
        for (premise, statement) in [
            (
                subset(var("X"), var("B")),
                member(var("X"), Term::Power(var("A").boxed())),
            ),
            (
                subset(var("Y"), var("A")),
                member(var("X"), Term::Power(var("A").boxed())),
            ),
            (subset(var("X"), var("A")), member(var("X"), var("A"))),
        ] {
            let refused = proves(Rule::PowerSetIn, std::slice::from_ref(&premise), &statement);
            assert!(refused.is_err(), "power_set_in concluded `{statement}`");
        }
    }

    /// The other direction: a member of a power set is a subset, and the binder the conclusion
    /// names is the one the fact's own set binds.
    #[test]
    fn power_set_out_reads_the_power_set_it_cites() {
        let fact = member(var("X"), Term::Power(var("A").boxed()));
        assert!(
            proves(
                Rule::PowerSetOut,
                std::slice::from_ref(&fact),
                &subset(var("X"), var("A"))
            )
            .is_ok(),
            "power_set_out refused `all x in X: x in A`"
        );
        for (premise, statement) in [
            (fact.clone(), subset(var("Y"), var("A"))),
            (fact.clone(), subset(var("X"), var("B"))),
            (member(var("X"), var("A")), subset(var("X"), var("A"))),
        ] {
            let refused = proves(Rule::PowerSetOut, &[premise], &statement);
            assert!(refused.is_err(), "power_set_out concluded `{statement}`");
        }
    }

    /// The power set of a set constant is the constant of the sort `Set T`, so it holds every
    /// term of its element sort; the power set of anything else is a proper subset and holds only
    /// what the sort does not give away, so it is refused.
    #[test]
    fn z_in_reaches_the_power_set_of_a_constant_and_no_other_power_set() {
        for inner in [
            Term::Ints,
            Term::Seq(Box::new(SortName::Int)),
            Term::Opaque("Group".to_owned()),
            Term::Power(Term::Ints.boxed()),
        ] {
            let set = Term::Power(inner.boxed());
            assert!(holds(set.clone()).is_ok(), "z_in refused `a in {set}`");
        }
        for inner in [
            Term::Empty,
            Term::Var("Group".to_owned()),
            Term::Inter(Term::Ints.boxed(), Term::Ints.boxed()),
        ] {
            let set = Term::Power(inner.boxed());
            assert!(holds(set.clone()).is_err(), "z_in concluded `a in {set}`");
        }
    }
}
