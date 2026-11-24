import Research.NoiseSelectedRectification.R7FixedMatrixJacobianCompensatedScaling20260919

/-!
# Integrated scalar-rescaling covariance for the Jacobian-compensated kernel (R7)

The pointwise Jacobian-compensated scaling law descends exactly through the
Bochner integral.  This is a finite fixed-matrix composition atom: it makes
explicit how the geometric factor `|r|^q` is retained before the precision
change, while imposing no moving-matrix or nonlinear NSR-S claim.
-/

namespace VPSP.R7FixedMatrixJacobianCompensatedIntegralScaling20260919

open MeasureTheory Matrix
open VPSP.R7FixedMatrixJacobianCompensatedNormalizer20260919
open VPSP.R7AffineBranchFixedMatrixPhaseBridge
open VPSP.R7FixedMatrixJacobianCompensatedScaling20260919

noncomputable section

/-- Exact integrated covariance under scalar rescaling of the normal map. -/
theorem integral_jacobianCompensatedKernel_smul_matrix_eq
    {q : ℕ} (r : ℝ) (A : Matrix (Fin q) (Fin q) ℝ) (s : ℝ)
    (c : EuclideanSpace ℝ (Fin q)) :
    (∫ x : EuclideanSpace ℝ (Fin q),
        jacobianCompensatedKernel (r • A) s c x) =
      |r| ^ q *
        (∫ x : EuclideanSpace ℝ (Fin q),
          jacobianCompensatedKernel A (s * r ^ 2) c x) := by
  calc
    (∫ x : EuclideanSpace ℝ (Fin q),
        jacobianCompensatedKernel (r • A) s c x) =
        ∫ x : EuclideanSpace ℝ (Fin q),
          |r| ^ q * jacobianCompensatedKernel A (s * r ^ 2) c x := by
            apply integral_congr_ae
            filter_upwards [] with x
            exact jacobianCompensatedKernel_smul_matrix_eq r A s c x
    _ = |r| ^ q *
        (∫ x : EuclideanSpace ℝ (Fin q),
          jacobianCompensatedKernel A (s * r ^ 2) c x) := by
            rw [integral_const_mul]

/-- The integrated covariance followed by the exact compensated normalizer
cancellation: for positive precision and nonzero scale, the precision-scaled
mass remains the universal Gaussian constant. -/
theorem scaled_integral_jacobianCompensatedKernel_smul_matrix_eq_pi_power
    {q : ℕ} (r : ℝ) (A : Matrix (Fin q) (Fin q) ℝ) {s : ℝ}
    (hs : 0 < s) (hr : r ≠ 0) (hdet : A.det ≠ 0)
    (c : EuclideanSpace ℝ (Fin q)) :
    (Real.sqrt s) ^ q *
        (∫ x : EuclideanSpace ℝ (Fin q),
          jacobianCompensatedKernel (r • A) s c x) =
      (2 * Real.pi) ^ ((q : ℝ) / 2) := by
  rw [integral_jacobianCompensatedKernel_eq_commonNormalizer (r • A) hs
        (by
          rw [Matrix.det_smul]
          simp only [Fintype.card_fin]
          exact mul_ne_zero (pow_ne_zero q hr) hdet) c]
  unfold commonPrecisionNormalizer
  have hsqrt : Real.sqrt s ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hs)
  field_simp [hsqrt]

end
end VPSP.R7FixedMatrixJacobianCompensatedIntegralScaling20260919

#print axioms VPSP.R7FixedMatrixJacobianCompensatedIntegralScaling20260919.integral_jacobianCompensatedKernel_smul_matrix_eq
#print axioms VPSP.R7FixedMatrixJacobianCompensatedIntegralScaling20260919.scaled_integral_jacobianCompensatedKernel_smul_matrix_eq_pi_power
