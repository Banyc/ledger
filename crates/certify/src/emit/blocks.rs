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
    let held = kept(cited);
    vec![
        format!("have {held} := {cited}"),
        format!("obtain ⟨{witness}, h{opening}⟩ := {held}"),
    ]
}

pub(super) fn rcases(cited: &str, left: u32, right: u32) -> Vec<String> {
    let held = kept(cited);
    vec![
        format!("have {held} := {cited}"),
        format!("rcases {held} with h{left} | h{right}"),
    ]
}

/// The copy an elimination destructs: `obtain` and `rcases` clear the hypothesis they read, and a step
/// below the block may still cite that fact, so the block destructs a copy and the name keeps it.
/// Guillemets, which no ledger name spells, so no name a step reads shadows it.
fn kept(cited: &str) -> String {
    format!("«{cited}:kept»")
}

pub(super) fn close(last: u32) -> Vec<String> {
    vec![format!("exact h{last}")]
}
