//! The rules that read membership: entering and leaving a comprehension, the empty set, and `Z`.

use ast::{Atom, Formula, Term};

use super::{Facts, same};
use crate::env::{Quiet, sort_of};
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

/// Every term is an element of the set constant of its own sort: `t in Z`, `t in Rat`, `t in Real`,
/// `t in Complex`, `t in Any`, `t in Seq T`, and `t in Group` for a declared carrier. The power set
/// of a term is the set constant of the sorts it holds, so `t in power_set(s)` holds when `t` and
/// `s` have one sort and `t` is a set of its elements. `well_sorted` has unified the term's sort with
/// that constant's element sort, so the constant arm needs no environment; the power set arm reads
/// its element's sort to refuse membership of a term that is not a set of that sort.
pub fn z_in(facts: &Facts<'_>, statement: &Formula) -> Result<(), String> {
    let Formula::Atom(Atom::In(element, set)) = statement else {
        return Err(
            "z_in concludes `t in S`, where `S` is the set constant of `t`'s sort".to_owned(),
        );
    };
    if is_sort_constant(set) {
        return Ok(());
    }
    let Term::Power(inner) = set else {
        return Err(
            "z_in concludes `t in S`, where `S` is the set constant of `t`'s sort".to_owned(),
        );
    };
    let mut sorts = facts.sorts.clone();
    let held = sort_of(inner, facts.scope, facts.env, &mut sorts, &mut Quiet)?;
    let element = sort_of(element, facts.scope, facts.env, &mut sorts, &mut Quiet)?;
    let found = sorts.find(&element);
    sorts.unify(&found, &held).map_err(|_| {
        format!(
            "z_in concludes `{element} in power_set({inner})`, and `{element}` has sort {found}, \
             whose elements are not the elements of `{inner}`"
        )
    })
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
    use ast::{Atom, Formula, Rule, Term};

    use crate::env::Env;
    use crate::rules::check;
    use crate::sort::{Scope, Sort, Sorts};

    fn holds(set: Term, scope: &Scope) -> Result<(), String> {
        let statement = Formula::Atom(Atom::In(Term::Var("a".to_owned()), set));
        check(
            Rule::ZIn,
            &[],
            &[],
            &[],
            &statement,
            &Env::default(),
            scope,
            &Sorts::default(),
        )
    }

    fn bound(sort: Sort) -> Scope {
        let mut scope = Scope::default();
        scope.bind("a".to_owned(), sort);
        scope
    }

    /// The rule concludes membership in the set constant a sort names, `t in Z`, `t in Rat`,
    /// `t in Real`, `t in Complex`, `t in Any` and `t in Group` alike, and in no other set: not a
    /// variable, not an intersection, and not a power set of a term `t` is no set of.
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
                holds(constant.clone(), &Scope::default()).is_ok(),
                "z_in refused `a in {constant}`"
            );
        }
        for other in [
            Term::Empty,
            Term::Var("Group".to_owned()),
            Term::Inter(Term::Ints.boxed(), Term::Ints.boxed()),
        ] {
            assert!(
                holds(other.clone(), &Scope::default()).is_err(),
                "z_in concluded `a in {other}`"
            );
        }
    }

    /// The power set of a term holds every set of its elements and nothing else: `a in power_set(Z)`
    /// is `a : Set Int`, so a `Set Rat` and a `Rat` are both refused.
    #[test]
    fn z_in_reaches_a_power_set_at_the_element_sort_alone() {
        let set = Term::Power(Term::Ints.boxed());
        assert!(
            holds(set.clone(), &bound(Sort::Set(Box::new(Sort::Int)))).is_ok(),
            "z_in refused `a in power_set(Z)` at `a : Set Int`"
        );
        for wrong in [
            Sort::Int,
            Sort::Rat,
            Sort::Set(Box::new(Sort::Rat)),
            Sort::Seq(Box::new(Sort::Int)),
        ] {
            assert!(
                holds(set.clone(), &bound(wrong.clone())).is_err(),
                "z_in concluded `a in power_set(Z)` at `a : {wrong}`"
            );
        }
    }
}
