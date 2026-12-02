//! The one axiom: a set inside `Z>=0` that has an element has a least element.

use ast::{Atom, Formula, Term};

use super::{Facts, same};

pub fn well_ordering(facts: &Facts<'_>, statement: &Formula) -> Result<(), String> {
    let set = facts.term(0)?;
    let inhabitant = facts.reference(0)?;
    let Formula::Atom(Atom::In(_, inside)) = inhabitant else {
        return Err(format!(
            "well_ordering needs an element of `{set}`, not `{inhabitant}`"
        ));
    };
    if inside != set {
        return Err(format!(
            "well_ordering takes an element of `{set}` and this one is in `{inside}`"
        ));
    }
    let bounded = facts.reference(1)?;
    let Formula::All(inside) = bounded else {
        return Err(format!(
            "well_ordering needs `all v in {set}: 0 < v || 0 = v`, not `{bounded}`"
        ));
    };
    if inside.set != *set {
        return Err(format!(
            "well_ordering bounds `{set}` and the premise ranges over `{}`",
            inside.set
        ));
    }
    let own = Term::Var(inside.var.clone());
    let zero = Term::Int(0);
    let floor = Formula::Or(
        Formula::Atom(Atom::Lt(zero.clone(), own.clone())).boxed(),
        Formula::Atom(Atom::Eq(zero, own)).boxed(),
    );
    same(facts, &floor, &inside.body, "the set inside Z>=0")?;
    let Formula::Some(least) = statement else {
        return Err(format!(
            "well_ordering concludes `some m in {set}: …`, not `{statement}`"
        ));
    };
    if least.set != *set {
        return Err(format!(
            "well_ordering concludes over `{set}` and states `{}`",
            least.set
        ));
    }
    let Formula::All(floor) = least.body.as_ref() else {
        return Err(format!(
            "well_ordering concludes a least element, and `{statement}` is not one"
        ));
    };
    if floor.set != *set {
        return Err(format!(
            "well_ordering compares inside `{set}` and states `{}`",
            floor.set
        ));
    }
    let bound = Term::Var(least.var.clone());
    let other = Term::Var(floor.var.clone());
    let comparison = Formula::Or(
        Formula::Atom(Atom::Lt(bound.clone(), other.clone())).boxed(),
        Formula::Atom(Atom::Eq(bound, other)).boxed(),
    );
    same(
        facts,
        &comparison,
        &floor.body,
        "the least element's comparison",
    )
}
