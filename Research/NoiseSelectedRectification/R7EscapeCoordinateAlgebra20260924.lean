import Mathlib

/-! Algebra for the positive R7 escape inverse coordinate. -/
namespace VPSP.R7EscapeCoordinateAlgebra20260924

/-- The positive escape inverse square coordinate is strictly positive. -/
theorem exp_mul_sub_one_pos (A r : ℝ) (hA : 0 < A) (hr : 0 < r) :
    0 < Real.exp (A * r) - 1 := by
  have h : 0 < A * r := mul_pos hA hr
  linarith [Real.add_one_lt_exp (ne_of_gt h)]

/-- The logarithmic escape coordinate inverts `t = exp(A*r)-1`. -/
theorem log_one_add_exp_mul_sub_one_div_eq (A r : ℝ) (hA : 0 < A) :
    Real.log (1 + (Real.exp (A * r) - 1)) / A = r := by
  rw [show 1 + (Real.exp (A * r) - 1) = Real.exp (A*r) by ring,
    Real.log_exp]
  field_simp

end VPSP.R7EscapeCoordinateAlgebra20260924
#print axioms VPSP.R7EscapeCoordinateAlgebra20260924.exp_mul_sub_one_pos
#print axioms VPSP.R7EscapeCoordinateAlgebra20260924.log_one_add_exp_mul_sub_one_div_eq
