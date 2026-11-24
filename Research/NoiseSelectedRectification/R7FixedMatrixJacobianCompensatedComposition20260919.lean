import Research.NoiseSelectedRectification.R7FixedMatrixJacobianCompensatedIntegralScaling20260919

/-!
# Composition covariance for the Jacobian-compensated fixed-matrix kernel (R7)

This atom combines matrix composition with scalar rescaling before integration.
It is an exact finite-dimensional identity and does not assert a moving-matrix or
nonlinear NSR-S limit.
-/

namespace VPSP.R7FixedMatrixJacobianCompensatedComposition20260919

open MeasureTheory Matrix
open VPSP.R7FixedMatrixJacobianCompensatedNormalizer20260919
open VPSP.R7FixedMatrixJacobianCompensatedIntegralScaling20260919
open VPSP.R7FixedMatrixScaledNormalizerIdentity20260919
open VPSP.R7AffineBranchFixedMatrixPhaseBridge

noncomputable section

/-- Scalar rescaling commutes with right composition under the integrated
Jacobian-compensated kernel, with the expected `|r|^q` factor. -/
theorem integral_jacobianCompensatedKernel_smul_mul_eq
    {q : ℕ} (r : ℝ) (A B : Matrix (Fin q) (Fin q) ℝ) (s : ℝ)
    (c : EuclideanSpace ℝ (Fin q)) :
    (∫ x : EuclideanSpace ℝ (Fin q),
        jacobianCompensatedKernel ((r • A) * B) s c x) =
      |r| ^ q *
        (∫ x : EuclideanSpace ℝ (Fin q),
          jacobianCompensatedKernel (A * B) (s * r ^ 2) c x) := by
  rw [Matrix.smul_mul]
  exact integral_jacobianCompensatedKernel_smul_matrix_eq r (A * B) s c

/-- For two invertible fixed maps, the composed and scalar-rescaled
Jacobian-compensated mass has the universal precision-scaled Gaussian value. -/
theorem scaled_integral_jacobianCompensatedKernel_smul_mul_eq_pi_power
    {q : ℕ} (r : ℝ) (A B : Matrix (Fin q) (Fin q) ℝ) {s : ℝ}
    (hs : 0 < s) (hr : r ≠ 0) (hA : A.det ≠ 0) (hB : B.det ≠ 0)
    (c : EuclideanSpace ℝ (Fin q)) :
    (Real.sqrt s) ^ q *
        (∫ x : EuclideanSpace ℝ (Fin q),
          jacobianCompensatedKernel ((r • A) * B) s c x) =
      (2 * Real.pi) ^ ((q : ℝ) / 2) := by
  rw [integral_jacobianCompensatedKernel_eq_commonNormalizer ((r • A) * B) hs
        (by
          rw [Matrix.det_mul, Matrix.det_smul]
          simp only [Fintype.card_fin]
          exact mul_ne_zero (mul_ne_zero (pow_ne_zero q hr) hA) hB) c]
  unfold commonPrecisionNormalizer
  have hsqrt : Real.sqrt s ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hs)
  field_simp [hsqrt]

end
end VPSP.R7FixedMatrixJacobianCompensatedComposition20260919

#print axioms VPSP.R7FixedMatrixJacobianCompensatedComposition20260919.integral_jacobianCompensatedKernel_smul_mul_eq
#print axioms VPSP.R7FixedMatrixJacobianCompensatedComposition20260919.scaled_integral_jacobianCompensatedKernel_smul_mul_eq_pi_power
