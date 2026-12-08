//! The guarded `repeat` laws: a symbolic count builds its sequence through `List.replicate`, and the
//! premise each law carries is applied as its guard: `nonneg_of_guard` reads the count, so a step
//! citing another premise fails to elaborate. Every line is Lean's own.

/// One more copy conses the entry onto the `k`-copy sequence: `List.replicate` counts its `Nat`
/// argument by the successor, so reading the guard as a non-negative count is the whole of the step.
pub(super) fn repeat_succ(_head: &str, count: &str, guard: &str) -> Vec<String> {
    vec![
        format!("have hnat : ({count} + (1 : ℤ)).toNat = {count}.toNat + 1 := by"),
        format!("  have hnn : (0 : ℤ) ≤ {count} := Ledger.nonneg_of_guard {guard}"),
        "  omega".to_owned(),
        "rw [hnat]".to_owned(),
        "rfl".to_owned(),
    ]
}

/// The repeated sequence reads exactly its count: `List.length_replicate` counts the copies, and
/// `Int.toNat_of_nonneg` reads that `Nat` back as the `Int` count the ledger states.
pub(super) fn repeat_length(_head: &str, count: &str, guard: &str) -> Vec<String> {
    vec![
        format!("have hall : (0 : ℤ) ≤ {count} := Ledger.nonneg_of_guard {guard}"),
        "rw [Ledger.length_eq, List.length_replicate, Int.ofNat_eq_natCast, \
         Int.toNat_of_nonneg hall]"
            .to_owned(),
    ]
}

/// Every index inside the count reads the one repeated entry: `nth` at the `Nat` the index came from
/// is the list's element there, and `List.getElem_replicate` is that element.
pub(super) fn repeat_nth(head: &str, count: &str, index: &str, guard: &str) -> Vec<String> {
    vec![
        format!("have hi : (0 : ℤ) ≤ {index} := Ledger.range_nonneg {guard}"),
        format!("have hj : (0 : ℤ) ≤ {count} := by have := Ledger.range_lt {guard}; omega"),
        format!("have hnat : {index} = Int.ofNat {index}.toNat := (Ledger.ofNat_toNat hi).symm"),
        format!("have hlt : {index}.toNat < (List.replicate {count}.toNat {head}).length := by"),
        "  rw [List.length_replicate]".to_owned(),
        format!("  have hcast : ({index}.toNat : ℤ) < ({count}.toNat : ℤ) := by"),
        "    rw [Int.toNat_of_nonneg hi, Int.toNat_of_nonneg hj]".to_owned(),
        format!("    exact Ledger.range_lt {guard}"),
        "  exact_mod_cast hcast".to_owned(),
        format!(
            "rw [hnat, Ledger.nth_ofNat_eq_get (List.replicate {count}.toNat {head}) \
             {index}.toNat hlt, List.get_eq_getElem]"
        ),
        "exact List.getElem_replicate hlt".to_owned(),
    ]
}

/// One more copy folds to the entry times the `k`-copy fold: `List.prod` of a `cons` is the entry
/// times the product of the tail, and the successor is the same count `repeat_succ` reads.
pub(super) fn product_repeat_succ(_head: &str, count: &str, guard: &str) -> Vec<String> {
    vec![
        format!("have hnat : ({count} + (1 : ℤ)).toNat = {count}.toNat + 1 := by"),
        format!("  have hnn : (0 : ℤ) ≤ {count} := Ledger.nonneg_of_guard {guard}"),
        "  omega".to_owned(),
        "rw [hnat]".to_owned(),
        "rfl".to_owned(),
    ]
}

/// The product is a function of its sequence, so the step is `List.prod` applied to the cited
/// equality: the kernel states the equation in that equality's own order, so the one guard is the
/// whole of the proof.
pub(super) fn product_equal(guard: &str) -> Vec<String> {
    vec![format!("exact congrArg List.prod {guard}")]
}

/// A count at most zero repeats no entry: the guard reads the `Nat` count as zero, and
/// `List.replicate 0` is the empty sequence.
pub(super) fn repeat_nonpos(_head: &str, count: &str, guard: &str) -> Vec<String> {
    vec![
        format!("have hnat : {count}.toNat = 0 := Ledger.toNat_eq_zero_of_not_pos {guard}"),
        "rw [hnat]".to_owned(),
        "rfl".to_owned(),
    ]
}
