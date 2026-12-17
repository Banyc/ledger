//! The set rules: the two set operators' membership, the family union's, comprehension, the empty set,
//! and `Z`.

use ast::{Atom, Formula, Term};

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
        Term::Comprehend(bind) => match comprehend_condition(bind, name, binder) {
            Some(condition) => {
                format!("Set.mem_sep_iff.mpr ⟨Set.mem_univ {name}, {condition}⟩")
            }
            None => format!("Set.mem_univ {name}"),
        },
        _ => format!("Set.mem_univ {name}"),
    }
}

/// The condition of a comprehension the power-set or pair-set definition wrote, as a proof for the
/// element the z_in goal names; `None` for any other comprehension.
fn comprehend_condition(bind: &ast::Bind, name: &str, binder: &mut usize) -> Option<String> {
    if let Formula::All(all) = bind.body.as_ref()
        && matches!(&all.set, Term::Var(var) if var == &bind.var)
        && let Formula::Atom(Atom::In(element, inner)) = all.body.as_ref()
        && matches!(element, Term::Var(var) if var == &all.var)
    {
        let held = format!("x{binder}");
        *binder += 1;
        return Some(format!(
            "fun {held} _ => {}",
            member_at(inner, &held, binder)
        ));
    }
    if let Formula::Some(first) = bind.body.as_ref()
        && let Formula::Some(second) = first.body.as_ref()
        && let Formula::Atom(Atom::Eq(left, right)) = second.body.as_ref()
    {
        let (pair, holds) = if matches!(left, Term::Var(var) if var == &bind.var) {
            (right, true)
        } else if matches!(right, Term::Var(var) if var == &bind.var) {
            (left, true)
        } else {
            (right, false)
        };
        if holds
            && let Term::Pair(a, b) = pair
            && matches!(a.as_ref(), Term::Var(var) if var == &first.var)
            && matches!(b.as_ref(), Term::Var(var) if var == &second.var)
        {
            let first_name = format!("({name}).1");
            let second_name = format!("({name}).2");
            let first_member = member_at(&first.set, &first_name, binder);
            let second_member = member_at(&second.set, &second_name, binder);
            return Some(format!(
                "⟨{first_name}, {first_member}, ⟨{second_name}, {second_member}, rfl⟩⟩"
            ));
        }
    }
    None
}
