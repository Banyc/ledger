//! The equality rules: reflexivity, replacement, and extensionality of sets.

pub(super) fn eq_refl() -> Vec<String> {
    vec!["first | exact rfl | (simp_all; done)".to_owned()]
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

/// `h : a = b` read right to left on the goal: the cited fact is the goal's own statement with `b`
/// replaced by `a`, and the reduction may have taken the fact past the occurrence the goal writes, so
/// the goal is rewritten to the fact and handed to `exact`. `<;>` because the rewrite may close it.
pub(super) fn eq_subst_goal_back(equality: &str, subject: &str) -> Vec<String> {
    vec![format!("rw [← {equality}] <;> exact {subject}")]
}

/// The same, read left to right.
pub(super) fn eq_subst_goal_forward(equality: &str, subject: &str) -> Vec<String> {
    vec![format!("rw [{equality}] <;> exact {subject}")]
}

/// Two `all` facts, each stating membership in the other set.
pub(super) fn set_ext(first: &str, second: &str) -> Vec<String> {
    vec![
        "apply Set.ext".to_owned(),
        "intro x".to_owned(),
        format!("exact ⟨{first} x, {second} x⟩"),
    ]
}
