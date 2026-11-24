import Research.NoiseSelectedRectification.R7FixedMatrixNormalizedDensityRescaling20260921
import Research.NoiseSelectedRectification.R7AffineTiltedMatrixCOV

/-!
# Exact normal-coordinate expectation law for a fixed R7 Gaussian matrix

A normalized Jacobian-compensated fixed-matrix Gaussian sends its affine normal
coordinate to the standard precision-`s` Euclidean Gaussian, tested against
any continuous real observable.  This is an exact finite-dimensional
change-of-variables identity.  It does not construct the proposed `(X,W)`
joint law, establish total-variation convergence, treat a moving matrix, or
make an NSR-S claim.
-/

namespace VPSP.R7FixedMatrixNormalCoordinateExpectation20260921

open Matrix MeasureTheory
open VPSP.R7AffineBranchFixedMatrixPhaseBridge
open VPSP.R7SquareMatrixGaussianIntegral
open VPSP.R7AffineTiltedMatrixCOV
open VPSP.R7FixedMatrixJacobianCompensatedNormalizer20260919
open VPSP.R7FixedMatrixNormalizedDensityRescaling20260921

noncomputable section

/-- Testing the normalized Jacobian-compensated fixed-matrix density after
its affine normal-coordinate map gives the standard precision Gaussian
expectation. -/
theorem integral_normalizedJacobianCompensatedDensity_normalCoordinate_eq
    {q : ℕ} (h : EuclideanSpace ℝ (Fin q) → ℝ) (hh : Continuous h)
    (A : Matrix (Fin q) (Fin q) ℝ) {s : ℝ}
    (hs : 0 < s) (hdet : A.det ≠ 0)
    (c : EuclideanSpace ℝ (Fin q)) :
    (∫ x : EuclideanSpace ℝ (Fin q),
      h (euclideanMatrixMap A (x - c)) *
        normalizedJacobianCompensatedDensity A s c x) =
      (∫ u : EuclideanSpace ℝ (Fin q),
        h u * Real.exp (-(s * ‖u‖ ^ 2) / 2)) /
        commonPrecisionNormalizer q s := by
  have hcommon : commonPrecisionNormalizer q s ≠ 0 := by
    unfold commonPrecisionNormalizer
    positivity
  have hdetabs : |A.det| ≠ 0 := abs_ne_zero.mpr hdet
  rw [show (∫ x : EuclideanSpace ℝ (Fin q),
      h (euclideanMatrixMap A (x - c)) *
        normalizedJacobianCompensatedDensity A s c x) =
      (|A.det| / commonPrecisionNormalizer q s) *
        ∫ x : EuclideanSpace ℝ (Fin q),
          h (euclideanMatrixMap A (x - c)) *
            Real.exp (-(s * ‖euclideanMatrixMap A (x - c)‖ ^ 2) / 2) by
    rw [← MeasureTheory.integral_const_mul]
    apply MeasureTheory.integral_congr_ae
    filter_upwards with x
    unfold normalizedJacobianCompensatedDensity jacobianCompensatedKernel affinePrecisionKernel
    rw [norm_sq_euclideanMatrixMap_eq_gramEnergy]
    ring]
  rw [integral_affineEuclideanMatrixGaussian_pullbackTilt_eq h hh A s c hdet]
  field_simp [hdetabs, hcommon]

/-- The constant observable recovers the literal unit mass of the normalized
fixed-matrix density and identifies its normal-coordinate Gaussian mass. -/
theorem integral_normalizedJacobianCompensatedDensity_normalCoordinate_one
    {q : ℕ} (A : Matrix (Fin q) (Fin q) ℝ) {s : ℝ}
    (hs : 0 < s) (hdet : A.det ≠ 0)
    (c : EuclideanSpace ℝ (Fin q)) :
    (∫ x : EuclideanSpace ℝ (Fin q),
      normalizedJacobianCompensatedDensity A s c x) = 1 :=
  integral_normalizedJacobianCompensatedDensity_eq_one A hs hdet c

end
end VPSP.R7FixedMatrixNormalCoordinateExpectation20260921

#print axioms VPSP.R7FixedMatrixNormalCoordinateExpectation20260921.integral_normalizedJacobianCompensatedDensity_normalCoordinate_eq
#print axioms VPSP.R7FixedMatrixNormalCoordinateExpectation20260921.integral_normalizedJacobianCompensatedDensity_normalCoordinate_one
