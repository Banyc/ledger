//! The non-negative premise the index-reading former's length law carries.

use ast::{Atom, Formula, Rule, Term};

/// The count a `0 < k || 0 = k` premise guards, which is what makes the length law true: at `k = -1`
/// the former opens no position and its length is not `-1`.
pub(super) fn nonnegative(rule: Rule, premise: &Formula, count: &Term) -> Result<(), String> {
    let expected = Formula::Or(
        Formula::Atom(Atom::Lt(Term::Int(0), count.clone())).boxed(),
        Formula::Atom(Atom::Eq(Term::Int(0), count.clone())).boxed(),
    );
    if *premise == expected {
        Ok(())
    } else {
        Err(format!(
            "{rule} reads `{expected}` as its premise, and this line cites `{premise}`"
        ))
    }
}
