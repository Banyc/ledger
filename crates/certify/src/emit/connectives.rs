//! The propositional rules: `&&`, `||`, `=>` and `!`.

pub(super) fn modus_ponens(implication: &str, argument: &str) -> Vec<String> {
    vec![format!("exact {implication} {argument}")]
}

pub(super) fn not_elim(negation: &str, argument: &str) -> Vec<String> {
    vec![format!("exact {negation} {argument}")]
}

pub(super) fn and_intro(left: &str, right: &str) -> Vec<String> {
    vec![format!("exact ⟨{left}, {right}⟩")]
}

pub(super) fn and_elim_l(held: &str) -> Vec<String> {
    vec![format!("exact {held}.left")]
}

pub(super) fn and_elim_r(held: &str) -> Vec<String> {
    vec![format!("exact {held}.right")]
}

pub(super) fn or_intro_l(held: &str) -> Vec<String> {
    vec![format!("exact Or.inl {held}")]
}

pub(super) fn or_intro_r(held: &str) -> Vec<String> {
    vec![format!("exact Or.inr {held}")]
}
