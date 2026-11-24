import Mathlib

/-!
# Gram-determinant algebra for the R7 fixed-matrix phase family

This module isolates the matrix identity used in the fixed invertible-matrix
normal-coordinate reduction.  It does not formalize Gaussian integration,
matrix cutoff estimates, or any asymptotic or total-variation statement.
-/

namespace VPSP.R7MatrixGramDeterminantLeanAtom

noncomputable section

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The Gram determinant is the square of the determinant. -/
theorem det_transpose_mul_self (A : Matrix n n ℝ) :
    (A.transpose * A).det = A.det ^ 2 := by
  rw [det_mul, det_transpose]
  ring

/-- The nonnegative square root of a real Gram determinant is the absolute
determinant.  This is the determinant factor used by the R7 matrix reduction. -/
theorem sqrt_det_transpose_mul_self (A : Matrix n n ℝ) :
    Real.sqrt ((A.transpose * A).det) = |A.det| := by
  rw [det_transpose_mul_self]
  exact Real.sqrt_sq_eq_abs _

/-- A nonsingular real matrix has strictly positive Gram determinant. -/
theorem det_transpose_mul_self_pos {A : Matrix n n ℝ} (hA : A.det ≠ 0) :
    0 < (A.transpose * A).det := by
  rw [det_transpose_mul_self]
  exact sq_pos_of_ne_zero hA

/-- The inverse square-root Gram factor is exactly the inverse absolute
determinant wherever the R7 reduction writes this coefficient. -/
theorem inv_sqrt_det_transpose_mul_self (A : Matrix n n ℝ) :
    (Real.sqrt ((A.transpose * A).det))⁻¹ = |A.det|⁻¹ := by
  rw [sqrt_det_transpose_mul_self]

/-- Invertibility makes the inverse determinant coefficient strictly positive. -/
theorem inv_abs_det_pos {A : Matrix n n ℝ} (hA : A.det ≠ 0) :
    0 < |A.det|⁻¹ := by
  exact inv_pos.mpr (abs_pos.mpr hA)

/-- The determinant of a scalar diagonal `d` by `d` matrix is the expected
power.  At `c = 2`, this supplies the determinant calculation behind the
explicit unequal-branch regression `A_+ = 2 I_d`. -/
theorem det_scalar_diagonal (d : ℕ) (c : ℝ) :
    (diagonal (fun _ : Fin d => c)).det = c ^ d := by
  rw [det_diagonal]
  simp

end

end VPSP.R7MatrixGramDeterminantLeanAtom

#print axioms VPSP.R7MatrixGramDeterminantLeanAtom.det_transpose_mul_self
#print axioms VPSP.R7MatrixGramDeterminantLeanAtom.sqrt_det_transpose_mul_self
#print axioms VPSP.R7MatrixGramDeterminantLeanAtom.det_transpose_mul_self_pos
#print axioms VPSP.R7MatrixGramDeterminantLeanAtom.inv_sqrt_det_transpose_mul_self
#print axioms VPSP.R7MatrixGramDeterminantLeanAtom.inv_abs_det_pos
#print axioms VPSP.R7MatrixGramDeterminantLeanAtom.det_scalar_diagonal
