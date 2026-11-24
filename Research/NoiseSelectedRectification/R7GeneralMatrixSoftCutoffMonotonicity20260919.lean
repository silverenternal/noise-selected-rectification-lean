import Research.NoiseSelectedRectification.R7GeneralMatrixSoftCutoffSpectral

/-!
# Precision monotonicity for the general fixed-matrix soft cutoff (R7)

The determinant soft cutoff decreases with precision for every positive
semidefinite fixed matrix.  This is a coordinate-free finite-dimensional atom;
it does not make an asymptotic claim for a moving or nonlinear matrix field.
-/

namespace VPSP.R7GeneralMatrixSoftCutoffMonotonicity20260919

open Matrix
open VPSP.R7GeneralMatrixSoftCutoffSpectral
open VPSP.R7MatrixSoftCutoffLeanAtom
open VPSP.R7MatrixSoftCutoffProductLeanAtom

noncomputable section

/-- A nonnegative scalar spectral channel is antitone in the log-precision. -/
theorem spectralSoftCutoff_antitone_precision {s t a : ℝ}
    (hst : s ≤ t) (ha : 0 ≤ a) :
    spectralSoftCutoff t a ≤ spectralSoftCutoff s a := by
  unfold spectralSoftCutoff
  apply (inv_le_inv₀ (by positivity) (by positivity)).2
  apply Real.sqrt_le_sqrt
  gcongr

/-- The arbitrary-coordinate determinant soft cutoff is antitone in
log-precision for every positive-semidefinite fixed matrix. -/
theorem matrixSoftCutoff_antitone_precision
    {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (hM : M.PosSemidef) {s t : ℝ}
    (hst : s ≤ t) :
    matrixSoftCutoff t M ≤ matrixSoftCutoff s M := by
  rw [matrixSoftCutoff_eq_spectralSoftCutoffProduct M hM t,
    matrixSoftCutoff_eq_spectralSoftCutoffProduct M hM s]
  apply Finset.prod_le_prod
  · intro i hi
    exact spectralSoftCutoff_nonneg (hM.eigenvalues_nonneg i)
  · intro i hi
    exact spectralSoftCutoff_antitone_precision hst (hM.eigenvalues_nonneg i)

/-- In particular, the inverse-Gram cutoff of every invertible fixed matrix is
antitone in precision. -/
theorem matrixSoftCutoff_inverseGram_antitone_precision
    {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (hA : A.det ≠ 0) {s t : ℝ}
    (hst : s ≤ t) :
    matrixSoftCutoff t (inverseGram A) ≤ matrixSoftCutoff s (inverseGram A) := by
  exact matrixSoftCutoff_antitone_precision (inverseGram A)
    (inverseGram_posDef A hA).posSemidef hst

end
end VPSP.R7GeneralMatrixSoftCutoffMonotonicity20260919

#print axioms VPSP.R7GeneralMatrixSoftCutoffMonotonicity20260919.spectralSoftCutoff_antitone_precision
#print axioms VPSP.R7GeneralMatrixSoftCutoffMonotonicity20260919.matrixSoftCutoff_antitone_precision
#print axioms VPSP.R7GeneralMatrixSoftCutoffMonotonicity20260919.matrixSoftCutoff_inverseGram_antitone_precision
