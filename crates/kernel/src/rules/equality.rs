//! The rules that read `=`: reflexivity, replacement, and extensionality of sets.

use ast::{Atom, Formula, Term};

use super::{Facts, same};
use crate::subst::{Fresh, replace_term, substitute};

/// `t = t`.
pub fn eq_refl(_facts: &Facts<'_>, statement: &Formula) -> Result<(), String> {
    match statement {
        Formula::Atom(Atom::Eq(left, right)) if left == right => Ok(()),
        _ => Err("eq_refl states `t = t` for one term `t`".to_owned()),
    }
}

/// `a = b` and any statement `F` yield `F` with `a` replaced by `b`, in either direction.
pub fn eq_subst(facts: &Facts<'_>, statement: &Formula) -> Result<(), String> {
    let equality = facts.reference(0)?;
    let subject = facts.reference(1)?;
    let Formula::Atom(Atom::Eq(left, right)) = equality else {
        return Err(format!("eq_subst needs an equality, not `{equality}`"));
    };
    let mut fresh = Fresh::default();
    let forwards = replace_term(subject, left, right, &mut fresh);
    if same(
        facts,
        &forwards,
        statement,
        "the statement with the equal term replaced",
    )
    .is_ok()
    {
        return Ok(());
    }
    let mut fresh = Fresh::default();
    let backwards = replace_term(subject, right, left, &mut fresh);
    same(
        facts,
        &backwards,
        statement,
        "the statement with the equal term replaced",
    )
}

/// Two `all` facts, each stating membership in the other set, yield the sets equal.
pub fn set_ext(facts: &Facts<'_>, statement: &Formula) -> Result<(), String> {
    let first = facts.reference(0)?;
    let second = facts.reference(1)?;
    let (Formula::All(left), Formula::All(right)) = (first, second) else {
        return Err(format!(
            "set_ext needs two `all` facts, not `{first}` and `{second}`"
        ));
    };
    let mut fresh = Fresh::default();
    let renamed = substitute(
        &right.body,
        &right.var,
        &Term::Var(left.var.clone()),
        &mut fresh,
    );
    let inside = Formula::Atom(Atom::In(Term::Var(left.var.clone()), right.set.clone()));
    same(facts, &inside, &left.body, "membership in the second set")?;
    let outside = Formula::Atom(Atom::In(Term::Var(left.var.clone()), left.set.clone()));
    same(facts, &renamed, &outside, "membership in the first set")?;
    same(
        facts,
        statement,
        &Formula::Atom(Atom::Eq(left.set.clone(), right.set.clone())),
        "the equality of the two sets",
    )
}
