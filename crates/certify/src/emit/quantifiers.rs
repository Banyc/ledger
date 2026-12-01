//! The quantifier rules: instantiate an `all`, or offer a witness to a `some`.

pub(super) fn all_elim(all: &str, witness: &str, membership: &str) -> Vec<String> {
    vec![format!("exact {all} {witness} {membership}")]
}

/// A `Seq` binder states no membership guard, so its instance needs no membership premise.
pub(super) fn all_elim_direct(all: &str, witness: &str) -> Vec<String> {
    vec![format!("exact {all} {witness}")]
}

pub(super) fn some_intro(witness: &str, membership: &str, body: &str) -> Vec<String> {
    vec![format!("exact ⟨{witness}, {membership}, {body}⟩")]
}
