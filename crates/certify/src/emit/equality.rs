//! The equality rules: reflexivity, replacement, and extensionality of sets.

pub(super) fn eq_refl() -> Vec<String> {
    vec!["exact rfl".to_owned()]
}

/// `h : a = b` used right to left, so the goal goes back to the cited statement.
pub(super) fn eq_subst_back(equality: &str, subject: &str) -> Vec<String> {
    vec![format!("rw [← {equality}]"), format!("exact {subject}")]
}

/// `h : a = b` used left to right, so the goal goes back to the cited statement.
pub(super) fn eq_subst_forward(equality: &str, subject: &str) -> Vec<String> {
    vec![format!("rw [{equality}]"), format!("exact {subject}")]
}

/// Two `all` facts, each stating membership in the other set.
pub(super) fn set_ext(first: &str, second: &str) -> Vec<String> {
    vec![
        "apply Set.ext".to_owned(),
        "intro x".to_owned(),
        format!("exact ⟨{first} x, {second} x⟩"),
    ]
}
