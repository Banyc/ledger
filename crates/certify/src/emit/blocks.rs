//! The block rules: how a nested proof opens, and how it closes at what the block reaches.

pub(super) fn intro(opening: u32) -> Vec<String> {
    vec![format!("intro h{opening}")]
}

pub(super) fn intro_var(var: &str, opening: u32) -> Vec<String> {
    vec![format!("intro {var} h{opening}")]
}

/// A `Seq` binder's intro: the variable alone, then the membership it would have assumed as `True`.
pub(super) fn intro_var_seq(var: &str, opening: u32) -> Vec<String> {
    vec![
        format!("intro {var}"),
        format!("have h{opening} : True := trivial"),
    ]
}

pub(super) fn obtain(witness: &str, opening: u32, cited: &str) -> Vec<String> {
    vec![format!("obtain ⟨{witness}, h{opening}⟩ := {cited}")]
}

pub(super) fn rcases(cited: &str, left: u32, right: u32) -> Vec<String> {
    vec![format!("rcases {cited} with h{left} | h{right}")]
}

pub(super) fn close(last: u32) -> Vec<String> {
    vec![format!("exact h{last}")]
}
