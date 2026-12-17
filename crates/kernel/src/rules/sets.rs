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
pub fn z_in(facts: &Facts<'_>, statement: &Formula) -> Result<(), String> {
    let Formula::Atom(Atom::In(element, set)) = statement else {
        return Err(
            "z_in concludes `t in S`, where `S` is the set constant of `t`'s sort".to_owned(),
        );
    };
    if is_set_constant(set) {
        return Ok(());
    }
    if let Ok(Some(constant)) = facts.sorted_constant(element) {
        let constant = facts.normalize_term(&constant)?;
        let set = facts.normalize_term(set)?;
        if crate::subst::canonical(&constant) == crate::subst::canonical(&set) {
            return Ok(());
        }
    }
    Err("z_in concludes `t in S`, where `S` is the set constant of `t`'s sort".to_owned())
}

/// Whether a term is the set constant a sort names: the term `ast::sort::constant` builds for it, or
/// the power set of one, since `power_set` of a whole universe is again a whole universe. `z_in`
/// concludes it and `data_induction` requires it of the step's `a`, so the two read one table.
pub(super) fn is_set_constant(term: &Term) -> bool {
    matches!(term, Term::Universe(_)) || ast::sort::constant_sort(term).is_some()
}

#[cfg(test)]
mod tests {
    use ast::{Atom, Formula, Rule, SortName, Term};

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

    /// The rule concludes membership in the set constant a sort names: every row's constant, `Z`,
    /// `Rat`, `Real`, `Complex` and `Any` alike, and the constant each form derives, `power_set(Z)`,
    /// `Seq Int` and a carrier's own name. No other set: not a variable and not an intersection.
    #[test]
    fn z_in_reaches_the_set_constant_and_no_other_set() {
        let mut constants: Vec<Term> = ast::sort::ROWS
            .iter()
            .map(|row| row.constant.clone())
            .collect();
        for sort in [
            SortName::Set(Box::new(SortName::Int)),
            SortName::Seq(Box::new(SortName::Int)),
            SortName::Opaque("Group".to_owned()),
        ] {
            constants.push(ast::sort::constant(&sort));
        }
        for constant in constants {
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

    /// `z_in` reaches a product's constant the way it reaches every other one, `pair_set(Z, Rat)`
    /// for a term of sort `Int * Rat`, and not an arbitrary `pair_set(D, C)`.
    #[test]
    fn z_in_reaches_a_products_constant_and_no_other_pair_set() {
        for sort in [
            SortName::Product(Box::new(SortName::Int), Box::new(SortName::Rat)),
            SortName::Product(
                Box::new(SortName::Int),
                Box::new(SortName::Product(
                    Box::new(SortName::Rat),
                    Box::new(SortName::Real),
                )),
            ),
        ] {
            let constant = ast::sort::constant(&sort);
            assert!(
                holds(constant.clone()).is_ok(),
                "z_in refused `a in {constant}`"
            );
        }
        for (left, right) in [
            (Term::Var("D".to_owned()), Term::Rats),
            (Term::Ints, Term::Var("C".to_owned())),
            (Term::Empty, Term::Rats),
        ] {
            let set = Term::PairSet(left.boxed(), right.boxed());
            assert!(holds(set.clone()).is_err(), "z_in concluded `a in {set}`");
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
