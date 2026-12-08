/-
  The ledger's Lean base: the definitions every emitted file imports. A ledger `length`, `nth`,
  `Range`, `gfold` and `powSeq` is the constant below, so the term the emitter writes and the
  statement Lean elaborates name one definition. Nothing here states a ledger law: a rule's proof is
  emitted beside the statement it closes, and `length_eq` is the one definitional fact the prelude's
  own proofs read.
-/
import Mathlib

/-- The ledger's opaque sort: a type with no equations, so an unbacked symbol keeps its freedom. -/
axiom Any : Type

namespace Ledger

/-- The ledger's `length`: `ℤ`-valued, and reducing on `nil` and `cons` as the ledger's rule
reduces it, so an emitted statement and the instance a citation reaches agree definitionally. -/
def length : List α → Int
  | [] => 0
  | _ :: xs => 1 + length xs

/-- The ledger's `nth`: the head at a literal index inside the list, and the element sort's
`default` at every other index, so it is total at every `ℤ` as the ledger's index is. It reduces
where the ledger's rule does: `nth (x :: xs) 0` is `x`, and a literal `n + 1` walks the tail; a
symbolic index stays put, as the guarded successor law needs. -/
def nth [Inhabited α] : List α → Int → α
  | [], _ => default
  | a :: _, Int.ofNat 0 => a
  | _ :: xs, Int.ofNat (n + 1) => nth xs (Int.ofNat n)
  | _ :: _, Int.negSucc _ => default

/-- The ledger's `Range`: the `ℤ`-valued bounds. -/
abbrev Range (n : Int) : Set Int :=
  {k ∈ (Set.univ : Set ℤ) | (((0 : ℤ) < k) ∨ ((0 : ℤ) = k)) ∧ (k < n)}

/-- `length` is the list's length, as an `Int`. -/
theorem length_eq {α : Type} {xs : List α} : length xs = Int.ofNat xs.length := by
  induction xs with
  | nil => rfl
  | cons _ xs ih =>
    show 1 + length xs = Int.ofNat (xs.length + 1)
    rw [ih, Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]
    push_cast
    ring

/-- The ledger's `gfold(A, O, e, xs)`: the left-associated product of the sequence under `O`, inside
the carrier `A`, and `e` at the empty sequence. The carrier is a parameter because the product is
chosen inside it: an unbounded choice pins no member of `A`, so no membership law could be read
back and no group statement reached. -/
noncomputable def gfold (A : Set (Set Int)) (O : Set (List (Set Int))) (e : Set Int) :
    List (Set Int) → Set Int
  | [] => e
  | x :: xs =>
      open Classical in
      if h : ∃ z : Set Int, z ∈ A ∧ [gfold A O e xs, x, z] ∈ O then Classical.choose h else e

/-- The ledger's `PowSeq`: `k` left-associated copies of `g` inside `A`, and `e` at `k ≤ 0`. -/
noncomputable def powSeq (A : Set (Set Int)) (O : Set (List (Set Int))) (e g : Set Int) :
    Int → List (Set Int) :=
  fun k => List.ofFn (fun i : Fin k.toNat => gfold A O e (List.replicate i.1 g))

end Ledger
