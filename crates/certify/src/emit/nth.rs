//! The guarded `nth` laws: a symbolic index reads its element through the pin's `List` recursion, and
//! the range premise each law carries is applied as its guard. Every line is Lean's own, and a tactic
//! block's indentation is Lean's.

use ast::{Atom, Formula, Term};

/// The premise each `nth` law carries is a range, so the count a step reads the index at is the
/// `Int` the guard bounds. The index is the `Nat` it came from, and `Ledger.nth_ofNat_eq_get` reads
/// the list's element there; `List.getElem_cons_succ` sheds the head.
pub(super) fn nth_cons_succ(head: &str, tail: &str, index: &str, guard: &str) -> Vec<String> {
    vec![
        format!("have hk : (0 : ℤ) ≤ {index} := Ledger.range_nonneg {guard}"),
        format!("have hone : Int.ofNat {index}.toNat = {index} := Ledger.ofNat_toNat hk"),
        format!("have hnat : {index} + (1 : ℤ) = Int.ofNat ({index}.toNat + 1) := by"),
        format!(
            "  have hsum : Int.ofNat ({index}.toNat + 1) = Int.ofNat {index}.toNat + Int.ofNat 1 \
             := Int.natCast_add _ _"
        ),
        "  rw [hsum, hone]".to_owned(),
        "  rfl".to_owned(),
        format!("calc Ledger.nth (List.cons {head} {tail}) ({index} + (1 : ℤ))"),
        format!(
            "    = Ledger.nth (List.cons {head} {tail}) (Int.ofNat ({index}.toNat + 1)) := by \
             rw [hnat]"
        ),
        format!("  _ = Ledger.nth {tail} (Int.ofNat {index}.toNat) := rfl"),
        format!("  _ = Ledger.nth {tail} {index} := congrArg (Ledger.nth {tail}) hone"),
    ]
}

pub(super) fn nth_cons_zero(guard: &str) -> Vec<String> {
    vec![format!("rw [← ({guard})]"), "rfl".to_owned()]
}

/// The index is inside the first sequence's range, so it is inside the appended sequence's: the
/// appended length is the sum, and `List.getElem_append_left` reads the first component there.
pub(super) fn nth_append_left(first: &str, second: &str, index: &str, guard: &str) -> Vec<String> {
    vec![
        format!("have hk : (0 : ℤ) ≤ {index} := Ledger.range_nonneg {guard}"),
        format!("have hnat : {index} = Int.ofNat {index}.toNat := (Ledger.ofNat_toNat hk).symm"),
        format!(
            "have hlt : {index}.toNat < ({first}).length := Ledger.lt_length_of_range {first} {guard}"
        ),
        format!("have hboth : {index}.toNat < (List.append {first} {second}).length := by"),
        format!("  show {index}.toNat < ({first} ++ {second}).length"),
        "  rw [List.length_append]".to_owned(),
        "  omega".to_owned(),
        format!("calc Ledger.nth (List.append {first} {second}) {index}"),
        format!(
            "    = Ledger.nth (List.append {first} {second}) (Int.ofNat {index}.toNat) := \
             congrArg _ hnat"
        ),
        format!(
            "  _ = (List.append {first} {second}).get ⟨{index}.toNat, hboth⟩ := \
             Ledger.nth_ofNat_eq_get _ {index}.toNat hboth"
        ),
        format!("  _ = (List.append {first} {second})[{index}.toNat] := List.get_eq_getElem"),
        format!("  _ = {first}[{index}.toNat] := List.getElem_append_left hlt"),
        format!(
            "  _ = {first}.get ⟨{index}.toNat, hlt⟩ := (List.get_eq_getElem (l := {first}) \
             (i := ⟨{index}.toNat, hlt⟩)).symm"
        ),
        format!(
            "  _ = Ledger.nth {first} (Int.ofNat {index}.toNat) := \
             (Ledger.nth_ofNat_eq_get {first} {index}.toNat hlt).symm"
        ),
        format!("  _ = Ledger.nth {first} {index} := congrArg (Ledger.nth {first}) hnat.symm"),
    ]
}

/// The index added to the first length is the second sequence's own, read at `List.getElem_append_right'`,
/// so the sum is the `Nat` that law splits.
pub(super) fn nth_append_right(first: &str, second: &str, index: &str, guard: &str) -> Vec<String> {
    vec![
        format!("have hj : (0 : ℤ) ≤ {index} := Ledger.range_nonneg {guard}"),
        format!(
            "have hlt : {index}.toNat < ({second}).length := Ledger.lt_length_of_range {second} {guard}"
        ),
        format!("have hcast : Int.ofNat {index}.toNat = {index} := Ledger.ofNat_toNat hj"),
        format!(
            "have hnat : Ledger.length {first} + {index} = Int.ofNat ({index}.toNat + \
             ({first}).length) := Ledger.length_add_ofNat {first} hj"
        ),
        format!(
            "have hstep : {index}.toNat + ({first}).length < (List.append {first} {second}).length \
             := by"
        ),
        format!("  show {index}.toNat + ({first}).length < ({first} ++ {second}).length"),
        "  rw [List.length_append]".to_owned(),
        "  omega".to_owned(),
        format!("calc Ledger.nth (List.append {first} {second}) (Ledger.length {first} + {index})"),
        format!(
            "    = Ledger.nth (List.append {first} {second}) (Int.ofNat ({index}.toNat + \
             ({first}).length)) := congrArg _ hnat"
        ),
        format!(
            "  _ = (List.append {first} {second}).get ⟨{index}.toNat + ({first}).length, hstep⟩ := \
             Ledger.nth_ofNat_eq_get _ ({index}.toNat + ({first}).length) hstep"
        ),
        format!(
            "  _ = (List.append {first} {second})[{index}.toNat + ({first}).length] := \
             List.get_eq_getElem"
        ),
        format!("  _ = {second}[{index}.toNat] := (List.getElem_append_right' {first} hlt).symm"),
        format!(
            "  _ = {second}.get ⟨{index}.toNat, hlt⟩ := (List.get_eq_getElem (l := {second}) \
             (i := ⟨{index}.toNat, hlt⟩)).symm"
        ),
        format!(
            "  _ = Ledger.nth {second} (Int.ofNat {index}.toNat) := \
             (Ledger.nth_ofNat_eq_get {second} {index}.toNat hlt).symm"
        ),
        format!("  _ = Ledger.nth {second} {index} := congrArg (Ledger.nth {second}) hcast"),
    ]
}

/// The count of a concatenation: `List.length_append` counts the two components, and
/// `Ledger.length_eq` reads both counts as the `Int`s the ledger's `length` is, so the induction is
/// the list's own. The shape is the rule's: two sequences appended, and their lengths summed.
pub(super) fn append_length_parts(statement: &Formula) -> Result<(Term, Term), String> {
    let shape = "length(append(xs, ys)) = length(xs) + length(ys)";
    let refused =
        || format!("append_length concludes `{shape}`, and this line concludes `{statement}`");
    let Formula::Atom(Atom::Eq(left, right)) = statement else {
        return Err(refused());
    };
    let Term::Length(appended) = left else {
        return Err(refused());
    };
    let Term::Append(first, second) = appended.as_ref() else {
        return Err(refused());
    };
    let sum = Term::Add(
        Term::Length(first.clone()).boxed(),
        Term::Length(second.clone()).boxed(),
    );
    if *right != sum {
        return Err(refused());
    }
    Ok(((**first).clone(), (**second).clone()))
}

/// The two counts `List.length_append` adds, read as the `Int`s `Ledger.length` values: the appended
/// count is the sum of the two, and `Int.natCast_add` is that sum in the `Int` the ledger states.
pub(super) fn append_length(first: &str, second: &str) -> Vec<String> {
    vec![
        format!(
            "have hlen : (List.append {first} {second}).length = ({first}).length + \
             ({second}).length := List.length_append"
        ),
        format!("calc Ledger.length (List.append {first} {second})"),
        format!("    = Int.ofNat (List.append {first} {second}).length := Ledger.length_eq"),
        format!("  _ = Int.ofNat (({first}).length + ({second}).length) := by rw [hlen]"),
        format!(
            "  _ = Int.ofNat ({first}).length + Int.ofNat ({second}).length := \
             Int.natCast_add _ _"
        ),
        format!("  _ = Ledger.length {first} + Ledger.length {second} := by"),
        format!("    rw [Ledger.length_eq (xs := {first}), Ledger.length_eq (xs := {second})]"),
    ]
}
