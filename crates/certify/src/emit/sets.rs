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

/// A membership in a set constant that is not a named one: the constant's own form is the chain a
/// proof reads, and the element is the goal's.
pub(super) fn z_in_constant(element: &str, set: &Term) -> Vec<String> {
    vec![format!("exact {}", constant_member(set, element))]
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

/// The proof that `name` is in `set`, for the set a quantifier's binder ranges over, or `None` where
/// that binder writes no membership: every sequence of a `Seq T` is of its sort, so Lean's binder
/// for one is unconditional.
pub(super) fn z_in_member(set: &Term, name: &str) -> Option<String> {
    match set {
        Term::Seq(_) => None,
        set => Some(constant_member(set, name)),
    }
}
