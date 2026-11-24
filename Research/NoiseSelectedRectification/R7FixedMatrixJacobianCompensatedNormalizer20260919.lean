import Research.NoiseSelectedRectification.R7FixedMatrixScaledNormalizerIdentity20260919

/-!
# Exact Jacobian-compensated fixed-matrix normalizer (R7)

Multiplying the affine normal-coordinate kernel by the absolute Jacobian of its
fixed invertible normal map cancels the determinant weight in the fibre
normalizer.  The resulting mass is exactly the common Gaussian normalizer,
independent of the branch matrix.  This is a finite, fixed-scale identity: it
contains no moving matrix field, singular branch, or nonlinear NSR-S claim.
-/

namespace VPSP.R7FixedMatrixJacobianCompensatedNormalizer20260919

open MeasureTheory Matrix
open VPSP.R7AffineBranchFixedMatrixPhaseBridge
open VPSP.R7FixedMatrixScaledNormalizerIdentity20260919

noncomputable section

/-- The affine kernel with its absolute determinant (Jacobian) factor restored. -/
def jacobianCompensatedKernel {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℝ) (s : ℝ)
    (c x : EuclideanSpace ℝ (Fin q)) : ℝ :=
  |A.det| * affinePrecisionKernel A s c x

/-- Exact cancellation of the inverse-determinant fibre weight. -/
theorem integral_jacobianCompensatedKernel_eq_commonNormalizer
    {q : ℕ} (A : Matrix (Fin q) (Fin q) ℝ) {s : ℝ}
    (hs : 0 < s) (hdet : A.det ≠ 0)
    (c : EuclideanSpace ℝ (Fin q)) :
    (∫ x : EuclideanSpace ℝ (Fin q), jacobianCompensatedKernel A s c x) =
      commonPrecisionNormalizer q s := by
  unfold jacobianCompensatedKernel
  rw [integral_const_mul,
    integral_affinePrecisionKernel_eq_commonNormalizer_mul_inverseDeterminantWeight
      A hs hdet c]
  unfold inverseDeterminantWeight
  have hdetabs : |A.det| ≠ 0 := abs_ne_zero.mpr hdet
  field_simp [hdetabs]

/-- After precision scaling, every fixed invertible branch has the same
Jacobian-compensated Gaussian mass. -/
theorem scaled_integral_jacobianCompensatedKernel_eq_pi_power
    {q : ℕ} (A : Matrix (Fin q) (Fin q) ℝ) {s : ℝ}
    (hs : 0 < s) (hdet : A.det ≠ 0)
    (c : EuclideanSpace ℝ (Fin q)) :
    (Real.sqrt s) ^ q *
        (∫ x : EuclideanSpace ℝ (Fin q), jacobianCompensatedKernel A s c x) =
      (2 * Real.pi) ^ ((q : ℝ) / 2) := by
  rw [integral_jacobianCompensatedKernel_eq_commonNormalizer A hs hdet c]
  unfold commonPrecisionNormalizer
  have hsqrt : Real.sqrt s ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hs)
  field_simp [hsqrt]

/-- The compensated mass is invariant under composition of two non-singular
fixed normal maps. -/
theorem integral_jacobianCompensatedKernel_mul_eq
    {q : ℕ} (A B : Matrix (Fin q) (Fin q) ℝ) {s : ℝ}
    (hs : 0 < s) (hA : A.det ≠ 0) (hB : B.det ≠ 0)
    (c : EuclideanSpace ℝ (Fin q)) :
    (∫ x : EuclideanSpace ℝ (Fin q),
        jacobianCompensatedKernel (A * B) s c x) =
      (∫ x : EuclideanSpace ℝ (Fin q),
        jacobianCompensatedKernel A s c x) := by
  rw [integral_jacobianCompensatedKernel_eq_commonNormalizer (A * B) hs
        (by rw [Matrix.det_mul]; exact mul_ne_zero hA hB) c,
    integral_jacobianCompensatedKernel_eq_commonNormalizer A hs hA c]

end
end VPSP.R7FixedMatrixJacobianCompensatedNormalizer20260919

#print axioms VPSP.R7FixedMatrixJacobianCompensatedNormalizer20260919.integral_jacobianCompensatedKernel_eq_commonNormalizer
#print axioms VPSP.R7FixedMatrixJacobianCompensatedNormalizer20260919.scaled_integral_jacobianCompensatedKernel_eq_pi_power
#print axioms VPSP.R7FixedMatrixJacobianCompensatedNormalizer20260919.integral_jacobianCompensatedKernel_mul_eq
