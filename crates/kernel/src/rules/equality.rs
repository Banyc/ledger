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

/// `a = b` and any statement `F` yield `F` with the equal term replaced: every `a` by `b` or every
/// `b` by `a`, in either direction, and one occurrence of it where the rest already agree. The
/// substitution is read on either side of the step — applied to the fact and compared with the step,
/// or to the step and compared with the fact — in the normal form the gate gives every statement, so
/// a rewrite the reducer closed on one side and left stuck on the other is that rewrite too.
pub fn eq_subst(facts: &Facts<'_>, statement: &Formula) -> Result<(), String> {
    let equality = facts.reference(0)?;
    let subject = facts.reference(1)?;
    let Formula::Atom(Atom::Eq(left, right)) = equality else {
        return Err(format!("eq_subst needs an equality, not `{equality}`"));
    };
    const WHAT: &str = "the statement with the equal term replaced";
    let mut fresh = Fresh::default();
    let forwards = replace_term(subject, left, right, &mut fresh);
    if same(facts, &forwards, statement, WHAT).is_ok() {
        return Ok(());
    }
    let mut fresh = Fresh::default();
    let backwards = replace_term(subject, right, left, &mut fresh);
    let refusal = same(facts, &backwards, statement, WHAT);
    if refusal.is_ok() {
        return Ok(());
    }
    let mut fresh = Fresh::default();
    let substituted_forwards = replace_term(statement, left, right, &mut fresh);
    if same(facts, &substituted_forwards, subject, WHAT).is_ok() {
        return Ok(());
    }
    let mut fresh = Fresh::default();
    let substituted_backwards = replace_term(statement, right, left, &mut fresh);
    if same(facts, &substituted_backwards, subject, WHAT).is_ok() {
        return Ok(());
    }
    refusal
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
