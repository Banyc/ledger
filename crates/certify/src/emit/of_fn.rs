//! The index-body former's two laws: its length at a non-negative count, and the body it reads at an
//! index inside that count, as `List.length_ofFn` and `List.getElem_ofFn` at the guard. Every line is
//! written separately, because a tactic block's indentation is Lean's.

/// The length is the count when the guard makes it non-negative: `List.length_ofFn` counts the `Fin`
/// the sequence is built over, and the guard is what reads that `Nat` back as the `Int` count.
pub(super) fn of_fn_length(count: &str) -> Vec<String> {
    vec![
        format!("have hk : (0 : ℤ) ≤ {count} := by omega"),
        "rw [Ledger.length_eq, List.length_ofFn, Int.ofNat_eq_natCast, \
         Int.toNat_of_nonneg hk]"
            .to_owned(),
    ]
}

/// The entry is the body at the index: the guard bounds the index below the count, `nth` at a `Nat`
/// reads the list's element there, and `List.ofFn` reads its function at that `Fin`. The prelude's
/// `range_nonneg` and `range_lt` read the guard, since a `simp` at it rewrites inside the count.
pub(super) fn of_fn_nth(
    element: &str,
    index: &str,
    count: &str,
    guard: &str,
    bridge: Option<&str>,
) -> Vec<String> {
    let non_negative = format!("(0 : ℤ) ≤ {index}");
    let inside = format!("{index}.toNat < ({count}).toNat");
    let mut lines = Vec::new();
    if let Some(bridge) = bridge {
        lines.push(format!("simp only [{bridge}]"));
    }
    lines.extend([
        format!("have hi0 : {non_negative} := Ledger.range_nonneg {guard}"),
        format!("have hik : {inside} := by"),
        format!("  have hbound : {index} < {count} := Ledger.range_lt {guard}"),
        "  omega".to_owned(),
        format!(
            "have hnat : ∀ (xs : List {element}) (m : Nat) (hm : m < xs.length), \
             Ledger.seq_nth xs (Int.ofNat m) = xs[m] := by"
        ),
        "  intro xs m".to_owned(),
        "  induction xs generalizing m with".to_owned(),
        "  | nil => intro hm; simp at hm".to_owned(),
        "  | cons a xs ih =>".to_owned(),
        "    intro hm".to_owned(),
        "    cases m with".to_owned(),
        "    | zero => rfl".to_owned(),
        "    | succ m =>".to_owned(),
        "      have hne : ¬ (0 : ℤ) = Int.ofNat (m + 1) := by".to_owned(),
        "        rw [Int.ofNat_eq_natCast]".to_owned(),
        "        exact_mod_cast Nat.succ_ne_zero m".to_owned(),
        "      have hsub : Int.ofNat (m + 1) - (1 : ℤ) = Int.ofNat m := by".to_owned(),
        "        rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]".to_owned(),
        "        push_cast".to_owned(),
        "        ring".to_owned(),
        "      simp only [Ledger.seq_nth, hne, ite_false, hsub]".to_owned(),
        "      exact ih m (by simpa using hm)".to_owned(),
        format!("rw [show {index} = Int.ofNat {index}.toNat from (Int.toNat_of_nonneg hi0).symm]"),
        format!("rw [hnat _ {index}.toNat (by simpa using hik), List.getElem_ofFn]"),
        "simp only [Fin.val_mk]".to_owned(),
        "rfl".to_owned(),
    ]);
    lines
}
