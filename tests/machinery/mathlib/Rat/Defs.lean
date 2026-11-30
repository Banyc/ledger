import Mathlib.Init

namespace Rat

/-- The square of a real is nonnegative. -/
theorem sq_nonneg (x : ℝ) : 0 ≤ x * x := mul_self_nonneg x
