import Research.NoiseSelectedRectification.R7GeneralMatrixSoftCutoffComparison20260919

/-!
# Quantitative finite-matrix soft-cutoff bound (R7)

A positive spectral channel gives an explicit reciprocal-exponential bound for
the full determinant cutoff.  This is the finite quantitative estimate used
before any possible cutoff limit; no moving/nonlinear matrix assertion is
made.
-/

namespace VPSP.R7GeneralMatrixSoftCutoffQuantitativeBound20260919

open Matrix
open VPSP.R7GeneralMatrixSoftCutoffSpectral
open VPSP.R7GeneralMatrixSoftCutoffComparison20260919

noncomputable section

/-- A positive eigenchannel gives an explicit reciprocal exponential bound for
the square of the full determinant soft cutoff. -/
theorem matrixSoftCutoff_sq_le_reciprocal_exp_channel
    {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (hM : M.PosDef) (s : ℝ) {j : n} :
    (matrixSoftCutoff s M) ^ 2 ≤
      (Real.exp s * hM.isHermitian.eigenvalues j)⁻¹ := by
  have hj : 0 < hM.isHermitian.eigenvalues j := hM.eigenvalues_pos j
  have hE : 0 < Real.exp s * hM.isHermitian.eigenvalues j :=
    mul_pos (Real.exp_pos s) hj
  rw [inv_eq_one_div]
  apply (le_div_iff₀ hE).2
  simpa [div_eq_mul_inv] using
    (matrixSoftCutoff_sq_mul_exp_mul_eigenvalue_le_one M hM.posSemidef s hj)

/-- The same reciprocal exponential bound for the inverse Gram of any fixed
invertible matrix. -/
theorem matrixSoftCutoff_inverseGram_sq_le_reciprocal_exp_channel
    {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (hA : A.det ≠ 0) (s : ℝ) {j : n} :
    (matrixSoftCutoff s (inverseGram A)) ^ 2 ≤
      (Real.exp s *
        (inverseGram_posDef A hA).isHermitian.eigenvalues j)⁻¹ := by
  exact matrixSoftCutoff_sq_le_reciprocal_exp_channel
    (inverseGram A) (inverseGram_posDef A hA) s

end
end VPSP.R7GeneralMatrixSoftCutoffQuantitativeBound20260919

#print axioms VPSP.R7GeneralMatrixSoftCutoffQuantitativeBound20260919.matrixSoftCutoff_sq_le_reciprocal_exp_channel
#print axioms VPSP.R7GeneralMatrixSoftCutoffQuantitativeBound20260919.matrixSoftCutoff_inverseGram_sq_le_reciprocal_exp_channel
