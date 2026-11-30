/-
Copyright (c) 2026 the ledger authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-- A doc comment whose prose wraps, as Mathlib's do, and a wrapped line reaches the first column:

theorem is a keyword, and a line that begins with it inside this comment is prose, not a
lemma) declaration of the module.
-/
import Mathlib.Init

namespace Rat

@[simp]
theorem rat_abs_zero : True := trivial

@[simp] theorem rat_abs_one : True := trivial

/-- Nested: /- a block inside a block -/ and the `theorem` below is the module's own. -/
protected theorem Rat.ofInt_zero (n : ℕ) : True := trivial

public noncomputable lemma mul_lt_l₀' (x : ℝ) : True := trivial

lemma mul_lt_l₀ (x : ℝ) : True := trivial

private lemma hidden : True := trivial

-- theorem not_a_declaration : True := trivial

theorem rat_abs_two : True := trivial
