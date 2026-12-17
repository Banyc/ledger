//! The set rules: the two set operators' membership, the family union's, comprehension, the empty set,
//! and `Z`.

use ast::Term;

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

/// A membership in a set constant that is not a named one: the constant's own form is the chain a
/// proof reads, and the element is the goal's.
pub(super) fn z_in_constant(element: &str, set: &Term) -> Vec<String> {
    vec![format!("exact {}", constant_member(set, element))]
}

/// A membership in `Set(w)`, the universe of the element sort of `w`: the term translates to a
/// `Set.univ` at that sort, so its membership is the same `Set.mem_univ`.
pub(super) fn z_in_universe(element: &str) -> Vec<String> {
    vec![format!("exact Set.mem_univ {element}")]
}

/// A sequence sort's membership is `True`, so its `z_in` step is discharged without a set.
pub(super) fn z_in_seq() -> Vec<String> {
    vec!["trivial".to_owned()]
}

/// The proof that a term is in a set constant, read off the constant's own form: `Set.mem_univ` at a
/// named one, one `fun` binder per `power_set`, and the two projections of a `pair_set`.
pub(super) fn constant_member(set: &Term, name: &str) -> String {
    let mut binder = 0;
    member_at(set, name, &mut binder)
}

fn member_at(set: &Term, name: &str, binder: &mut usize) -> String {
    match set {
        Term::Power(inner) => {
            let held = format!("x{binder}");
            *binder += 1;
            format!("fun {held} _ => {}", member_at(inner, &held, binder))
        }
        Term::PairSet(left, right) => format!(
            "Set.mem_prod.mpr ⟨{}, {}⟩",
            member_at(left, &format!("{name}.1"), binder),
            member_at(right, &format!("{name}.2"), binder)
        ),
        _ => format!("Set.mem_univ {name}"),
    }
}
