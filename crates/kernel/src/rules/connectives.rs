//! The rules that read `&&`, `||`, `=>`, and `!`.

use ast::{Atom, Formula};

use super::{Facts, same};

/// `P` and `P => Q` yield `Q`, in either citation order.
pub fn modus_ponens(facts: &Facts<'_>, statement: &Formula) -> Result<(), String> {
    let first = facts.reference(0)?;
    let second = facts.reference(1)?;
    for (left, right) in [(first, second), (second, first)] {
        if let Formula::Imply(antecedent, consequent) = left
            && **antecedent == *right
            && **consequent == *statement
        {
            return Ok(());
        }
    }
    Err(format!(
        "modus_ponens finds no `{statement}` in `{first}` and `{second}`"
    ))
}

/// `P` and `Q` yield `P && Q`.
pub fn and_intro(facts: &Facts<'_>, statement: &Formula) -> Result<(), String> {
    let joined = Formula::And(
        facts.reference(0)?.clone().boxed(),
        facts.reference(1)?.clone().boxed(),
    );
    same(
        facts,
        &joined,
        statement,
        "and_intro of the two cited facts",
    )
}

/// `P && Q` yields `P`.
pub fn and_elim_l(facts: &Facts<'_>, statement: &Formula) -> Result<(), String> {
    match facts.reference(0)? {
        Formula::And(left, _) => same(facts, left, statement, "the left side"),
        other => Err(format!("and_elim_l needs a conjunction, not `{other}`")),
    }
}

/// `P && Q` yields `Q`.
pub fn and_elim_r(facts: &Facts<'_>, statement: &Formula) -> Result<(), String> {
    match facts.reference(0)? {
        Formula::And(_, right) => same(facts, right, statement, "the right side"),
        other => Err(format!("and_elim_r needs a conjunction, not `{other}`")),
    }
}

/// `P` yields `P || Q`.
pub fn or_intro_l(facts: &Facts<'_>, statement: &Formula) -> Result<(), String> {
    match statement {
        Formula::Or(left, _) => same(facts, left, facts.reference(0)?, "the left side"),
        _ => Err("or_intro_l needs an `||` statement".to_owned()),
    }
}

/// `Q` yields `P || Q`.
pub fn or_intro_r(facts: &Facts<'_>, statement: &Formula) -> Result<(), String> {
    match statement {
        Formula::Or(_, right) => same(facts, right, facts.reference(0)?, "the right side"),
        _ => Err("or_intro_r needs an `||` statement".to_owned()),
    }
}

/// `P` and `!P` yield `false`, in either citation order.
pub fn not_elim(facts: &Facts<'_>, statement: &Formula) -> Result<(), String> {
    let first = facts.reference(0)?;
    let second = facts.reference(1)?;
    let negated =
        |left: &Formula, right: &Formula| matches!(left, Formula::Not(inner) if **inner == *right);
    if !negated(first, second) && !negated(second, first) {
        return Err(format!(
            "not_elim needs a statement and its negation, not `{first}` and `{second}`"
        ));
    }
    if statement != &Formula::Atom(Atom::Falsum) {
        return Err(format!(
            "not_elim concludes `false`, and the step says `{statement}`"
        ));
    }
    Ok(())
}
