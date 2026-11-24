import Research.NoiseSelectedRectification.R7GeneralMatrixSoftCutoffSpectral

/-!
# Positive-side square-root rearrangement for the fixed-matrix cutoff

This atom turns the denominator-cleared spectral estimate into the literal
manuscript-shaped decay bound for every real positive-definite matrix.  Its
scope is pointwise finite-dimensional matrix algebra; it makes no claim about
phase regions, integrals, or asymptotics.
-/

namespace VPSP.R7MatrixPositiveSideRearrangement

open Matrix
open VPSP.R7GeneralMatrixSoftCutoffSpectral

noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The positive definite determinant cutoff obeys the exact positive-side
bound obtained by taking the nonnegative square root of the spectral product
inequality. -/
theorem matrixSoftCutoff_le_det_inv_sqrt_mul_exp_neg_card
    (M : Matrix n n ℝ) (hM : M.PosDef) (s : ℝ) :
    matrixSoftCutoff s M ≤
      (Real.sqrt M.det)⁻¹ *
        Real.exp (-((Fintype.card n : ℝ) * s) / 2) := by
  have hdet : 0 < M.det := hM.det_pos
  have hq : 0 < (Real.exp s) ^ Fintype.card n * M.det :=
    mul_pos (pow_pos (Real.exp_pos s) _) hdet
  have hbound := matrixSoftCutoff_sq_mul_exp_card_mul_det_le_one M hM s
  have hsq : (matrixSoftCutoff s M) ^ 2 ≤
      ((Real.exp s) ^ Fintype.card n * M.det)⁻¹ := by
    have hdiv : (matrixSoftCutoff s M) ^ 2 ≤ 1 /
        ((Real.exp s) ^ Fintype.card n * M.det) :=
      (le_div_iff₀ hq).mpr (by simpa [mul_comm] using hbound)
    simpa only [one_div] using hdiv
  have hrhsq :
      ((Real.sqrt M.det)⁻¹ *
          Real.exp (-((Fintype.card n : ℝ) * s) / 2)) ^ 2 =
        ((Real.exp s) ^ Fintype.card n * M.det)⁻¹ := by
    rw [mul_pow, inv_pow, Real.sq_sqrt hdet.le, ← Real.exp_nat_mul]
    rw [_root_.mul_inv_rev]
    congr 1
    have hexp : (↑(2 : ℕ) : ℝ) * (-(↑(Fintype.card n) * s) / 2) =
        -(↑(Fintype.card n) * s) := by ring
    have hE : Real.exp (↑(2 : ℕ) * (-(↑(Fintype.card n) * s) / 2)) =
        Real.exp (-(↑(Fintype.card n) * s)) := by
      exact congrArg Real.exp hexp
    rw [hE, Real.exp_neg]
    congr 1
    rw [← Real.exp_nat_mul]
  rw [← hrhsq] at hsq
  have hleft : 0 ≤ matrixSoftCutoff s M :=
    matrixSoftCutoff_nonneg M hM.posSemidef s
  have hright : 0 ≤
      (Real.sqrt M.det)⁻¹ *
        Real.exp (-((Fintype.card n : ℝ) * s) / 2) :=
    mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.exp_pos _).le
  nlinarith

end

end VPSP.R7MatrixPositiveSideRearrangement

#print axioms VPSP.R7MatrixPositiveSideRearrangement.matrixSoftCutoff_le_det_inv_sqrt_mul_exp_neg_card
