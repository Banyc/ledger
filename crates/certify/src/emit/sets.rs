//! The set rules: comprehension, the empty set, and `Z`.

pub(super) fn comprehend_in(membership: &str, condition: &str) -> Vec<String> {
    vec![format!(
        "exact Set.mem_sep_iff.mpr ⟨{membership}, {condition}⟩"
    )]
}

pub(super) fn comprehend_out(held: &str) -> Vec<String> {
    vec![format!("exact Set.mem_sep_iff.mp {held}")]
}

pub(super) fn empty_elim(term: &str, held: &str) -> Vec<String> {
    vec![format!("exact (Set.notMem_empty {term}) {held}")]
}

pub(super) fn z_in() -> Vec<String> {
    vec!["exact Set.mem_univ _".to_owned()]
}

/// A sequence sort's membership is `True`, so its `z_in` step is discharged without a set.
pub(super) fn z_in_seq() -> Vec<String> {
    vec!["trivial".to_owned()]
}
