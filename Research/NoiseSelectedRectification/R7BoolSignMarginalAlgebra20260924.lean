import Mathlib

/-! Finite Bool-sign algebra for future scalar marginal alignment. -/
namespace VPSP.R7BoolSignMarginalAlgebra20260924

/-- Summing a sign-independent per-sign scalar density over counting Bool
produces exactly twice the one-branch density. -/
theorem sum_bool_const_eq_two_mul (f : ℝ → ℝ) (r : ℝ) :
    (∑ s : Bool, f r) = 2 * f r := by
  simp [two_mul]

/-- A sign-symmetric normalized scalar density assigns one half of its total
coefficient to each Bool branch. -/
theorem per_sign_half_of_total (a : ℝ) :
    (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * a = a := by ring

end VPSP.R7BoolSignMarginalAlgebra20260924
#print axioms VPSP.R7BoolSignMarginalAlgebra20260924.sum_bool_const_eq_two_mul
