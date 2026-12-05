//! The guarded `gfold` laws: the fold's step at a `cons` reads the product the premise names, and
//! the fold takes equal sequences to equal values through the pin's fold recursion.

pub(super) fn gfold_cons(
    carrier: &str,
    op: &str,
    identity: &str,
    sequence: &str,
    head: &str,
    guard: &str,
) -> Vec<String> {
    vec![format!(
        "exact Test.Seq.Gfold_cons {carrier} {op} {identity} {sequence} {head} {guard}"
    )]
}

pub(super) fn gfold_equal(
    carrier: &str,
    op: &str,
    identity: &str,
    from: &str,
    to: &str,
    guard: &str,
) -> Vec<String> {
    vec![format!(
        "exact Test.Seq.Gfold_equal {carrier} {op} {identity} {from} {to} {guard}"
    )]
}
