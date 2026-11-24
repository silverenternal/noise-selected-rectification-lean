import Research.NoiseSelectedRectification.R7MatrixPhaseManuscriptBridge

/-!
# Explicit determinant-coefficient cutoff decay for fixed matrices (R7)

This is a clean corollary of the general positive-side rearrangement: for an
invertible fixed matrix `A`, its inverse-Gram soft cutoff is bounded by the
literal coefficient `|det A|` times the dimension-dependent exponential.
-/

namespace VPSP.R7FixedMatrixDeterminantCutoffDecay20260919

open Matrix
open VPSP.R7GeneralMatrixSoftCutoffSpectral
open VPSP.R7MatrixPositiveSideRearrangement
open VPSP.R7MatrixPhaseManuscriptBridge

noncomputable section

/-- Explicit determinant-coefficient decay for an inverse-Gram fixed matrix. -/
theorem matrixSoftCutoff_inverseGram_le_abs_det_mul_exp_neg_card
    {q : ℕ} (A : Matrix (Fin q) (Fin q) ℝ) (hA : A.det ≠ 0) (s : ℝ) :
    matrixSoftCutoff s (inverseGram A) ≤
      |A.det| * Real.exp (-((q : ℝ) * s) / 2) := by
  rw [← inv_sqrt_det_inverseGram_eq_abs_det A hA]
  simpa using
    (matrixSoftCutoff_le_det_inv_sqrt_mul_exp_neg_card
      (inverseGram A) (inverseGram_posDef A hA) s)

end
end VPSP.R7FixedMatrixDeterminantCutoffDecay20260919

#print axioms VPSP.R7FixedMatrixDeterminantCutoffDecay20260919.matrixSoftCutoff_inverseGram_le_abs_det_mul_exp_neg_card
