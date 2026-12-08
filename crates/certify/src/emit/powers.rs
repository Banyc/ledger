//! The index-reading former's two laws: `List.ofFn` over the fold, so its length is
//! `List.length_ofFn` and its entry is `List.getElem_ofFn`. Every line is Lean's own, and a tactic
//! block's indentation is Lean's.

use ast::Term;

/// The five arguments of the index-reading former a step's equation names, and the index its read
/// law states: one shape, so the two laws read the sequence the same way.
pub(super) struct Powered {
    pub carrier: Term,
    pub op: Term,
    pub identity: Term,
    pub head: Term,
    pub count: Term,
    pub index: Option<Term>,
}

/// The length is the count: `List.length_ofFn` counts the `Fin` the sequence is built over, the
/// guard reads that `Nat` back as the `Int` count the ledger states, and the fold's arguments name
/// no part of it.
pub(super) fn powers_length(count: &str, guard: &str) -> Vec<String> {
    vec![
        format!("have hk : (0 : ℤ) ≤ {count} := Ledger.nonneg_of_guard {guard}"),
        "rw [Ledger.powSeq, Ledger.length_eq, List.length_ofFn, Int.ofNat_eq_natCast, \
         Int.toNat_of_nonneg hk]"
            .to_owned(),
    ]
}

/// The entry is the fold at the `Nat` the index came from: `Ledger.nth_ofNat_eq_get` reads the
/// sequence's element there, and `List.ofFn` reads its function at that `Fin`.
pub(super) fn powers_nth(
    carrier: &str,
    op: &str,
    identity: &str,
    head: &str,
    count: &str,
    index: &str,
    guard: &str,
) -> Vec<String> {
    let fold = format!("Ledger.gfold {carrier} {op} {identity}");
    let of_fn = format!(
        "List.ofFn (fun j : Fin {count}.toNat => {fold} (List.replicate (j : Nat) {head}))"
    );
    vec![
        format!("have hi : (0 : ℤ) ≤ {index} := Ledger.range_nonneg {guard}"),
        format!("have hik : {index} < {count} := Ledger.range_lt {guard}"),
        format!("have hk : (0 : ℤ) ≤ {count} := by omega"),
        format!("have hnat : {index} = Int.ofNat {index}.toNat := (Ledger.ofNat_toNat hi).symm"),
        format!("have hlt : {index}.toNat < {count}.toNat := by"),
        format!("  have hcast : ({index}.toNat : ℤ) < ({count}.toNat : ℤ) := by"),
        "    rw [Int.toNat_of_nonneg hi, Int.toNat_of_nonneg hk]".to_owned(),
        "    exact hik".to_owned(),
        "  exact_mod_cast hcast".to_owned(),
        format!("have hstep : {index}.toNat < ({of_fn}).length := by"),
        "  rw [List.length_ofFn]".to_owned(),
        "  exact hlt".to_owned(),
        format!("have hread : Ledger.nth ({of_fn}) (Int.ofNat {index}.toNat) ="),
        format!("    {fold} (List.replicate {index}.toNat {head}) := by"),
        format!("  rw [Ledger.nth_ofNat_eq_get _ {index}.toNat hstep, List.get_eq_getElem]"),
        "  rw [List.getElem_ofFn]".to_owned(),
        format!(
            "have hleft : Ledger.nth (Ledger.powSeq {carrier} {op} {identity} {head} {count}) \
             {index} ="
        ),
        format!(
            "    Ledger.nth (Ledger.powSeq {carrier} {op} {identity} {head} {count}) \
             (Int.ofNat {index}.toNat) := congrArg _ hnat"
        ),
        "rw [hleft]".to_owned(),
        "exact hread".to_owned(),
    ]
}
