//! The guarded `nth` laws: a symbolic index reads its element through the pin's `List` recursion, and
//! the range premise each law carries is applied as its guard. The zero law reads no recursion: the
//! guard's direction turns its index into the literal `Ledger.nth` reduces the head at.

use ast::{Atom, Formula, Term};

pub(super) fn nth_cons_succ(head: &str, tail: &str, index: &str, guard: &str) -> Vec<String> {
    vec![format!(
        "exact Test.Seq.Nth_cons_succ {head} {tail} {index} {guard}"
    )]
}

pub(super) fn nth_cons_zero(guard: &str) -> Vec<String> {
    vec![format!("rw [← ({guard})]"), "rfl".to_owned()]
}

pub(super) fn nth_append_left(first: &str, second: &str, index: &str, guard: &str) -> Vec<String> {
    vec![format!(
        "exact Test.Seq.Nth_append_left {first} {second} {index} {guard}"
    )]
}

pub(super) fn nth_append_right(first: &str, second: &str, index: &str, guard: &str) -> Vec<String> {
    vec![format!(
        "exact Test.Seq.Nth_append_right {first} {second} {index} {guard}"
    )]
}

/// The count of a concatenation: the pin's `Length_append` is polymorphic, so the two sequences are
/// the goal's and no sort is named. Another right side is not this law, and the emitter refuses it
/// rather than let Lean read the pin at a shape it does not state.
pub(super) fn append_length(statement: &Formula) -> Result<Vec<String>, String> {
    let shape = "length(append(xs, ys)) = length(xs) + length(ys)";
    let refused =
        || format!("append_length concludes `{shape}`, and this line concludes `{statement}`");
    let Formula::Atom(Atom::Eq(left, right)) = statement else {
        return Err(refused());
    };
    let Term::Length(appended) = left else {
        return Err(refused());
    };
    let Term::Append(first, second) = appended.as_ref() else {
        return Err(refused());
    };
    let sum = Term::Add(
        Term::Length(first.clone()).boxed(),
        Term::Length(second.clone()).boxed(),
    );
    if *right != sum {
        return Err(refused());
    }
    Ok(vec!["exact Test.Seq.Length_append _ _".to_owned()])
}
