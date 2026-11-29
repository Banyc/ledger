//! The one oracle: a constraint on one integer, decided from constraints as premises.

use ast::Formula;

use super::Facts;
use crate::arith;

pub fn arith(facts: &Facts<'_>, statement: &Formula) -> Result<(), String> {
    let premises = facts.premises();
    if arith::entails(premises, statement) {
        return Ok(());
    }
    Err(format!(
        "arith does not decide `{statement}` from {count} premise(s)",
        count = premises.len()
    ))
}
