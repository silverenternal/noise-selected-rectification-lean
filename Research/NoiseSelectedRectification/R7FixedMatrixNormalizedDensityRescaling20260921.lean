import Research.NoiseSelectedRectification.R7FixedMatrixJacobianCompensatedScaling20260919

/-!
# Exact normalized-density rescaling for a fixed R7 Gaussian matrix

For a fixed finite-dimensional invertible normal matrix, Jacobian compensation
makes scalar matrix rescaling identical to the corresponding precision change
at the *normalized pointwise density* level.  This is the rescaling portion of
the proposed joint-density calculation: it is not a construction of the full
`(X,W)` law, does not handle a polynomially varying scale, and makes no NSR-S
or publication-priority claim.
-/

namespace VPSP.R7FixedMatrixNormalizedDensityRescaling20260921

open Matrix
open VPSP.R7AffineBranchFixedMatrixPhaseBridge
open VPSP.R7FixedMatrixJacobianCompensatedNormalizer20260919
open VPSP.R7FixedMatrixJacobianCompensatedScaling20260919

noncomputable section

/-- The pointwise probability-density normalization of the
Jacobian-compensated fixed-matrix Gaussian kernel. -/
def normalizedJacobianCompensatedDensity {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℝ) (s : ℝ)
    (c x : EuclideanSpace ℝ (Fin q)) : ℝ :=
  jacobianCompensatedKernel A s c x / commonPrecisionNormalizer q s

/-- A scalar rescaling of a fixed normal matrix is exactly the same normalized
pointwise density as the corresponding positive precision transport. -/
theorem normalizedJacobianCompensatedDensity_smul_matrix_eq
    {q : ℕ} (r : ℝ) (A : Matrix (Fin q) (Fin q) ℝ) {s : ℝ}
    (hs : 0 < s) (hr : r ≠ 0)
    (c x : EuclideanSpace ℝ (Fin q)) :
    normalizedJacobianCompensatedDensity (r • A) s c x =
      normalizedJacobianCompensatedDensity A (s * r ^ 2) c x := by
  unfold normalizedJacobianCompensatedDensity
  rw [jacobianCompensatedKernel_smul_matrix_eq]
  unfold commonPrecisionNormalizer
  have hsqrt : Real.sqrt s ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hs)
  have habs : |r| ≠ 0 := abs_ne_zero.mpr hr
  have hpi : (2 * Real.pi) ^ ((q : ℝ) / 2) ≠ 0 := by positivity
  have hsqrtr : Real.sqrt (s * r ^ 2) = Real.sqrt s * |r| := by
    rw [Real.sqrt_mul hs.le, Real.sqrt_sq_eq_abs]
  rw [hsqrtr, mul_pow]
  field_simp [hsqrt, habs, hpi]

/-- For a positive precision and an invertible fixed matrix, the displayed
normalization is a literal probability density with respect to Euclidean
volume. -/
theorem integral_normalizedJacobianCompensatedDensity_eq_one
    {q : ℕ} (A : Matrix (Fin q) (Fin q) ℝ) {s : ℝ}
    (hs : 0 < s) (hdet : A.det ≠ 0)
    (c : EuclideanSpace ℝ (Fin q)) :
    (∫ x : EuclideanSpace ℝ (Fin q),
      normalizedJacobianCompensatedDensity A s c x) = 1 := by
  unfold normalizedJacobianCompensatedDensity
  rw [MeasureTheory.integral_div (commonPrecisionNormalizer q s)
      (jacobianCompensatedKernel A s c),
    integral_jacobianCompensatedKernel_eq_commonNormalizer A hs hdet c]
  have hcommon : commonPrecisionNormalizer q s ≠ 0 := by
    unfold commonPrecisionNormalizer
    positivity
  field_simp

end
end VPSP.R7FixedMatrixNormalizedDensityRescaling20260921

#print axioms VPSP.R7FixedMatrixNormalizedDensityRescaling20260921.normalizedJacobianCompensatedDensity_smul_matrix_eq
#print axioms VPSP.R7FixedMatrixNormalizedDensityRescaling20260921.integral_normalizedJacobianCompensatedDensity_eq_one
