//! The rules that leave a quantifier: instantiate an `all`, or offer a witness to a `some`.

use ast::{Atom, Formula};

use super::{Facts, same};
use crate::subst::{Fresh, substitute};

/// `all x in a: F(x)` and `t in a` yield `F(t)`.
pub fn all_elim(facts: &Facts<'_>, statement: &Formula) -> Result<(), String> {
    let fact = facts.reference(0)?;
    let membership = facts.reference(1)?;
    let witness = facts.term(0)?;
    let Formula::All(bind) = fact else {
        return Err("all_elim needs an `all` fact".to_owned());
    };
    let needed = Formula::Atom(Atom::In(witness.clone(), bind.set.clone()));
    same(facts, &needed, membership, "the instance's membership")?;
    let mut fresh = Fresh::default();
    let instance = substitute(&bind.body, &bind.var, witness, &mut fresh);
    same(facts, &instance, statement, "the instance")
}

/// `t in a` and `F(t)` yield `some x in a: F(x)`.
pub fn some_intro(facts: &Facts<'_>, statement: &Formula) -> Result<(), String> {
    let Formula::Some(bind) = statement else {
        return Err("some_intro needs a `some` statement".to_owned());
    };
    let witness = facts.term(0)?;
    let inside = facts.reference(0)?;
    same(
        facts,
        &Formula::Atom(Atom::In(witness.clone(), bind.set.clone())),
        inside,
        "the witness is in the set",
    )?;
    let mut fresh = Fresh::default();
    let instance = substitute(&bind.body, &bind.var, witness, &mut fresh);
    same(
        facts,
        &instance,
        facts.reference(1)?,
        "the instance the witness satisfies",
    )
}
