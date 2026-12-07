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

/// A subset is a member of the power set: the premise `all x in X: x in A` is Lean's `X ⊆ A`.
/// `Set.mem_powerset_iff` takes the two sets explicitly, so both are given as `_`.
pub(super) fn power_set_in(subset: &str) -> Vec<String> {
    vec![format!("exact (Set.mem_powerset_iff _ _).mpr {subset}")]
}

/// A member of the power set is a subset: the fact `X in power_set(A)` is Lean's `X ⊆ A`.
pub(super) fn power_set_out(held: &str) -> Vec<String> {
    vec![format!("exact (Set.mem_powerset_iff _ _).mp {held}")]
}

/// Either side of the union is a member of it: the premise names the one, and Lean's `Set.mem_union`
/// takes the element and the two sets before the two directions.
pub(super) fn union_in(either: &str) -> Vec<String> {
    vec![format!("exact (Set.mem_union _ _ _).mpr {either}")]
}

/// A member of the union is in one of the two sets.
pub(super) fn union_out(held: &str) -> Vec<String> {
    vec![format!("exact (Set.mem_union _ _ _).mp {held}")]
}

/// A member of a member of the family is a member of the family union: `Set.mem_sUnion` takes the
/// element and the family off the goal, so neither is given.
pub(super) fn s_union_in(held: &str) -> Vec<String> {
    vec![format!("exact Set.mem_sUnion.mpr {held}")]
}

/// A member of the family union is a member of a member of the family.
pub(super) fn s_union_out(held: &str) -> Vec<String> {
    vec![format!("exact Set.mem_sUnion.mp {held}")]
}

/// A pair is in the pair set its two components belong to: `Set.mk_mem_prod` takes the two
/// membership premises.
pub(super) fn pair_in(first: &str, second: &str) -> Vec<String> {
    vec![format!("exact Set.mk_mem_prod {first} {second}")]
}

/// A member of a pair set is the pair of its two components: `Set.mem_prod` reads the two
/// memberships off the membership, and the pair Lean builds from the projections is the element.
pub(super) fn pair_out(element: &str, held: &str) -> Vec<String> {
    vec![format!(
        "exact ⟨({element}).1, (Set.mem_prod.mp {held}).1, ({element}).2, \
         (Set.mem_prod.mp {held}).2, rfl⟩"
    )]
}

pub(super) fn z_in() -> Vec<String> {
    vec!["exact Set.mem_univ _".to_owned()]
}

/// A sequence sort's membership is `True`, so its `z_in` step is discharged without a set.
pub(super) fn z_in_seq() -> Vec<String> {
    vec!["trivial".to_owned()]
}

/// A membership in the power set of a set constant is a subset chain, one `fun` per `power_set`:
/// `Set.mem_univ` proves only the innermost layer, where the member sits in the constant's own
/// universe.
fn power_member(depth: usize) -> String {
    let mut text = String::new();
    for index in 0..depth {
        text.push_str(&format!("fun x{index} _ => "));
    }
    text.push_str(&format!("Set.mem_univ x{}", depth - 1));
    text
}

pub(super) fn z_in_power(depth: usize) -> Vec<String> {
    vec![format!("exact {}", power_member(depth))]
}

/// The number of `power_set` layers a term writes, which is the number of subset binders a
/// membership in it unfolds to.
pub(super) fn power_depth(term: &Term) -> usize {
    match term {
        Term::Power(inner) => 1 + power_depth(inner),
        _ => 0,
    }
}

/// The proof that `name` is in `set`, for the set a quantifier's binder ranges over, or `None` where
/// that binder writes no membership: every sequence of a `Seq T` is of its sort, so Lean's binder
/// for one is unconditional.
pub(super) fn z_in_member(set: &Term, name: &str) -> Option<String> {
    match set {
        Term::Seq(_) => None,
        Term::Power(_) => Some(power_member(power_depth(set))),
        _ => Some(format!("Set.mem_univ {name}")),
    }
}
