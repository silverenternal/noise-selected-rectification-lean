import Research.NoiseSelectedRectification.R7GeneralMatrixSoftCutoffMonotonicity20260919

/-!
# Finite general-matrix soft-cutoff comparison (R7)

The full determinant cutoff is bounded by each individual spectral channel.
This comparison is the finite-matrix form used to isolate one positive channel
in a matrix tail estimate.  It is exact and coordinate-free after the spectral
factorization; no moving-matrix or nonlinear NSR-S limit is claimed.
-/

namespace VPSP.R7GeneralMatrixSoftCutoffComparison20260919

open Matrix
open VPSP.R7GeneralMatrixSoftCutoffSpectral
open VPSP.R7MatrixSoftCutoffLeanAtom
open VPSP.R7MatrixSoftCutoffProductLeanAtom

noncomputable section

/-- The determinant soft cutoff is no larger than any selected nonnegative
spectral channel. -/
theorem matrixSoftCutoff_le_spectralChannel
    {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (hM : M.PosSemidef) (s : ℝ) {j : n} :
    matrixSoftCutoff s M ≤
      spectralSoftCutoff s (hM.isHermitian.eigenvalues j) := by
  rw [matrixSoftCutoff_eq_spectralSoftCutoffProduct M hM s]
  exact prod_le_factor Finset.univ
    (fun i => spectralSoftCutoff s (hM.isHermitian.eigenvalues i))
    (fun i hi => spectralSoftCutoff_nonneg (hM.eigenvalues_nonneg i))
    (fun i hi => spectralSoftCutoff_le_one (hM.eigenvalues_nonneg i))
    (Finset.mem_univ j)

/-- For an invertible fixed matrix, the inverse-Gram determinant cutoff is
bounded by every eigenchannel of the inverse Gram. -/
theorem matrixSoftCutoff_inverseGram_le_spectralChannel
    {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (hA : A.det ≠ 0) (s : ℝ) {j : n} :
    matrixSoftCutoff s (inverseGram A) ≤
      spectralSoftCutoff s
        ((inverseGram_posDef A hA).isHermitian.eigenvalues j) := by
  exact matrixSoftCutoff_le_spectralChannel (inverseGram A)
    (inverseGram_posDef A hA).posSemidef s

end
end VPSP.R7GeneralMatrixSoftCutoffComparison20260919

#print axioms VPSP.R7GeneralMatrixSoftCutoffComparison20260919.matrixSoftCutoff_le_spectralChannel
#print axioms VPSP.R7GeneralMatrixSoftCutoffComparison20260919.matrixSoftCutoff_inverseGram_le_spectralChannel
