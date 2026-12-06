//! The guarded `repeat` laws: a symbolic count builds its sequence through the pin's `List.replicate`
//! recursion, and the premise each law carries is applied as its guard.

pub(super) fn repeat_succ(head: &str, count: &str, guard: &str) -> Vec<String> {
    vec![format!("exact Test.Seq.Repeat_succ {head} {count} {guard}")]
}

pub(super) fn repeat_length(head: &str, count: &str, guard: &str) -> Vec<String> {
    vec![format!(
        "exact Test.Seq.Repeat_length {head} {count} {guard}"
    )]
}

pub(super) fn repeat_nth(head: &str, count: &str, index: &str, guard: &str) -> Vec<String> {
    vec![format!(
        "exact Test.Seq.Repeat_nth {head} {count} {index} {guard}"
    )]
}

pub(super) fn product_repeat_succ(head: &str, count: &str, guard: &str) -> Vec<String> {
    vec![format!(
        "exact Test.Seq.Product_repeat_succ {head} {count} {guard}"
    )]
}

/// The product is a function of its sequence, so the step is the pin's `List.prod` applied to the
/// cited equality of the two sequences: the equation's own terms are what Lean reads, and the rewrite
/// is the whole of the proof in either direction the step states.
pub(super) fn product_equal(guard: &str) -> Vec<String> {
    vec![format!("exact congrArg List.prod {guard}")]
}

pub(super) fn repeat_nonpos(head: &str, count: &str, guard: &str) -> Vec<String> {
    vec![format!(
        "exact Test.Seq.Repeat_nonpos {head} {count} {guard}"
    )]
}
