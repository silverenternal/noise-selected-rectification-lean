import Mathlib

/-!
# Determinant factoring atom for the active R7 fixed-matrix soft cutoff

This supplies the exact algebraic factorization used before the determinant
soft-cutoff in manuscript equation (49).  The inverse is supplied explicitly,
so this atom neither constructs a matrix inverse nor invokes a spectral
factorization.
-/

namespace VPSP.R7MatrixSoftCutoffFactorizationAtom

open Matrix

noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Factoring a positive Gram matrix from the negative-phase determinant.
The hypothesis is deliberately an explicit right inverse, which is the exact
algebra needed for this identity. -/
theorem one_add_exp_neg_smul_eq_factored
    (C Cinv : Matrix n n ℝ) (s : ℝ) (hprod : C * Cinv = 1) :
    1 + Real.exp (-s) • C =
      (Real.exp (-s) • C) * (1 + Real.exp s • Cinv) := by
  rw [mul_add, Matrix.smul_mul, Matrix.mul_one, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, ← Real.exp_add]
  have hexp : Real.exp (-s + s) = (1 : ℝ) := by simp
  rw [hexp, one_smul, hprod]
  abel

/-- The exact determinant factorization, retaining the supplied inverse
rather than silently replacing it by a non-verified inverse construction. -/
theorem det_one_add_exp_neg_smul_eq
    (C Cinv : Matrix n n ℝ) (s : ℝ) (hprod : C * Cinv = 1) :
    (1 + Real.exp (-s) • C).det =
      (Real.exp (-s)) ^ Fintype.card n * C.det *
        (1 + Real.exp s • Cinv).det := by
  rw [one_add_exp_neg_smul_eq_factored C Cinv s hprod, det_mul, det_smul]

end

end VPSP.R7MatrixSoftCutoffFactorizationAtom

#print axioms VPSP.R7MatrixSoftCutoffFactorizationAtom.one_add_exp_neg_smul_eq_factored
#print axioms VPSP.R7MatrixSoftCutoffFactorizationAtom.det_one_add_exp_neg_smul_eq
