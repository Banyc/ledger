//! The guarded `nth` laws: a symbolic index reads its element through the pin's `List` recursion, and
//! the range premise each law carries is applied as its guard.

pub(super) fn nth_cons_succ(head: &str, tail: &str, index: &str, guard: &str) -> Vec<String> {
    vec![format!(
        "exact Test.Seq.Nth_cons_succ {head} {tail} {index} {guard}"
    )]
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
