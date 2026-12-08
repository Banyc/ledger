//! The guarded `gfold` laws: the fold's step at a `cons` reads the product the premise names, and
//! the fold takes equal sequences to equal values through the pin's fold recursion. Every line is
//! Lean's own, and a tactic block's indentation is Lean's.

/// The fold at a `cons` chooses its member inside the carrier, so the guard is the choice the
/// definition makes: `Classical.choose` of that very witness is the value, and its specification is
/// the triple the ledger states.
pub(super) fn gfold_cons(
    carrier: &str,
    op: &str,
    identity: &str,
    sequence: &str,
    head: &str,
    guard: &str,
) -> Vec<String> {
    let fold = format!("Ledger.gfold {carrier} {op} {identity}");
    vec![
        format!(
            "have hstep : {fold} (List.cons {head} {sequence}) = Classical.choose {guard} := by"
        ),
        "  show (open Classical in".to_owned(),
        format!("    if h : ∃ z : Set Int, z ∈ {carrier} ∧ [{fold} {sequence}, {head}, z] ∈ {op}"),
        format!("    then Classical.choose h else {identity}) = Classical.choose {guard}"),
        format!("  rw [dite_eq_left {guard}]"),
        "rw [hstep]".to_owned(),
        format!("exact ⟨(Classical.choose_spec {guard}).2, (Classical.choose_spec {guard}).1⟩"),
    ]
}

/// The fold reads its sequence alone: the cited equality rewrites the sequence under the fold, and
/// the fold's own reduction is what is left. The three arguments are the fold's, so the citation is
/// the one term `congrArg` at the sequence the guard equates.
pub(super) fn gfold_equal(carrier: &str, op: &str, identity: &str, guard: &str) -> Vec<String> {
    vec![format!(
        "exact congrArg (Ledger.gfold {carrier} {op} {identity}) {guard}"
    )]
}
