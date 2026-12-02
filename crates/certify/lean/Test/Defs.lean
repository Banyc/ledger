/-
  The definitions and statements a `from:` or `source:` clause names, so the backed and ill-typed
  cases need no other tree. `--lean-root` names a built package; this one is built by `lake build
  Test` after the networked `lake exe cache get`.
-/
import Mathlib

namespace Test.Defs

/-- A `Prop`-valued definition for a nullary predicate. -/
def Short : Prop := True

/-- A statement an import cites: the ledger writes `0 < 1` over the same `Int`. -/
theorem zero_lt_one : (0 : ℤ) < 1 := Int.zero_lt_one

/-- A second name for `zero_lt_one`, so one module holds two declarations a tree may cite. -/
theorem one_pos : (0 : ℤ) < 1 := Int.one_pos

/-- A function a symbol of one argument abbreviates. -/
def zeta : ℂ → ℂ := fun z => z

/-- A function of the wrong result sort, for the case Lean must refuse. -/
def ill : ℂ → ℝ := fun _ => 0

end Test.Defs
