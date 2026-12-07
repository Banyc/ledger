//! The guarded `nth` laws: a symbolic index reads its element through the pin's `List` recursion, and
//! the range premise each law carries is applied as its guard. The zero law reads no recursion: the
//! guard's direction turns its index into the literal `Ledger.nth` reduces the head at.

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

/// The concatenation's count is the pin's induction, at the element sort the goal is read at: the
/// pin's `Length_append` is polymorphic, so the two sequences are the goal's and no sort is named.
pub(super) fn append_length() -> Vec<String> {
    vec!["exact Test.Seq.Length_append _ _".to_owned()]
}
