//! The equality rules: reflexivity, replacement, and extensionality of sets.

pub(super) fn eq_refl() -> Vec<String> {
    vec!["exact rfl".to_owned()]
}

/// `h : a = b` read right to left: the cited fact is rewritten until it states the goal.
pub(super) fn eq_subst_back(equality: &str, subject: &str) -> Vec<String> {
    vec![
        format!("rw [← {equality}] at {subject}"),
        format!("exact {subject}"),
    ]
}

/// `h : a = b` read left to right: the cited fact is rewritten until it states the goal.
pub(super) fn eq_subst_forward(equality: &str, subject: &str) -> Vec<String> {
    vec![
        format!("rw [{equality}] at {subject}"),
        format!("exact {subject}"),
    ]
}

/// Two `all` facts, each stating membership in the other set.
pub(super) fn set_ext(first: &str, second: &str) -> Vec<String> {
    vec![
        "apply Set.ext".to_owned(),
        "intro x".to_owned(),
        format!("exact ⟨{first} x, {second} x⟩"),
    ]
}
