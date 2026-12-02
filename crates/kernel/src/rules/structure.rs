//! The rules that need nothing but the shape of a statement.

use ast::{Bind, Formula};

use super::{Facts, same};

/// A fact in scope stands for itself.
pub fn hypothesis(facts: &Facts<'_>, statement: &Formula) -> Result<(), String> {
    same(facts, facts.reference(0)?, statement, "the cited fact")
}

/// `!(all x in a: F)` is `some x in a: !F`, and back.
pub fn duality(facts: &Facts<'_>, statement: &Formula) -> Result<(), String> {
    let fact = facts.reference(0)?;
    let dual =
        dual_of(fact).ok_or_else(|| format!("duality needs a quantified fact, not `{fact}`"))?;
    same(facts, &dual, statement, "the dual of the cited fact")
}

/// `!!P` yields `P`.
pub fn classical(facts: &Facts<'_>, statement: &Formula) -> Result<(), String> {
    let fact = facts.reference(0)?;
    let Formula::Not(inner) = fact else {
        return Err(format!("classical needs a double negation, not `{fact}`"));
    };
    let Formula::Not(core) = inner.as_ref() else {
        return Err(format!("classical needs a double negation, not `{fact}`"));
    };
    same(facts, core, statement, "the statement under two negations")
}

/// `false` yields anything.
pub fn ex_falso(facts: &Facts<'_>, _statement: &Formula) -> Result<(), String> {
    same(facts, &Formula::falsum(), facts.reference(0)?, "false")
}

/// The other witness of a quantifier: `!(all x in a: F)` is `some x in a: !F` and back.
fn dual_of(formula: &Formula) -> Option<Formula> {
    let negated = |bind: &Bind| Bind {
        var: bind.var.clone(),
        set: bind.set.clone(),
        body: Formula::Not(bind.body.clone()).boxed(),
    };
    match formula {
        Formula::Not(inner) => match inner.as_ref() {
            Formula::All(bind) => Some(Formula::Some(negated(bind))),
            Formula::Some(bind) => Some(Formula::All(negated(bind))),
            _ => None,
        },
        Formula::All(bind) => Some(Formula::Not(Formula::Some(negated(bind)).boxed())),
        Formula::Some(bind) => Some(Formula::Not(Formula::All(negated(bind)).boxed())),
        _ => None,
    }
}
