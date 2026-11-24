import Research.NoiseSelectedRectification.R7FixedMatrixJacobianCompensatedPrecisionTransport20260921

/-!
# Exact fair branch law for Jacobian-compensated fixed matrices (R7)

Two fixed invertible Gaussian branches at a common precision have equal total
Jacobian-compensated mass, even when their matrices and centres differ.
Consequently their normalized positive branch mass is exactly one half.  This
is a finite-dimensional fixed-scale identity only; it does not identify an
NSR-S branch allocation, moving matrix field, or nonlinear posterior law.
-/

namespace VPSP.R7FixedMatrixJacobianCompensatedBranchFairness20260921

open MeasureTheory Matrix
open VPSP.R7AffineBranchFixedMatrixPhaseBridge
open VPSP.R7FixedMatrixJacobianCompensatedNormalizer20260919

noncomputable section

/-- At one positive precision, any two invertible fixed branches have identical
Jacobian-compensated total mass. -/
theorem integral_jacobianCompensatedKernel_eq_of_common_precision
    {q : ℕ} (APlus AMinus : Matrix (Fin q) (Fin q) ℝ) {s : ℝ}
    (hs : 0 < s) (hdetPlus : APlus.det ≠ 0) (hdetMinus : AMinus.det ≠ 0)
    (cPlus cMinus : EuclideanSpace ℝ (Fin q)) :
    (∫ x : EuclideanSpace ℝ (Fin q), jacobianCompensatedKernel APlus s cPlus x) =
      ∫ x : EuclideanSpace ℝ (Fin q), jacobianCompensatedKernel AMinus s cMinus x := by
  rw [integral_jacobianCompensatedKernel_eq_commonNormalizer APlus hs hdetPlus cPlus,
    integral_jacobianCompensatedKernel_eq_commonNormalizer AMinus hs hdetMinus cMinus]

/-- The exact normalized positive mass of two common-precision
Jacobian-compensated fixed branches is `1 / 2`. -/
theorem jacobianCompensated_positiveBranchMass_eq_half
    {q : ℕ} (APlus AMinus : Matrix (Fin q) (Fin q) ℝ) {s : ℝ}
    (hs : 0 < s) (hdetPlus : APlus.det ≠ 0) (hdetMinus : AMinus.det ≠ 0)
    (cPlus cMinus : EuclideanSpace ℝ (Fin q)) :
    (∫ x : EuclideanSpace ℝ (Fin q), jacobianCompensatedKernel APlus s cPlus x) /
      ((∫ x : EuclideanSpace ℝ (Fin q), jacobianCompensatedKernel APlus s cPlus x) +
        ∫ x : EuclideanSpace ℝ (Fin q), jacobianCompensatedKernel AMinus s cMinus x) =
      (1 / 2 : ℝ) := by
  rw [integral_jacobianCompensatedKernel_eq_commonNormalizer APlus hs hdetPlus cPlus,
    integral_jacobianCompensatedKernel_eq_commonNormalizer AMinus hs hdetMinus cMinus]
  unfold commonPrecisionNormalizer
  have hsqrt : Real.sqrt s ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hs)
  field_simp [hsqrt]
  norm_num

end
end VPSP.R7FixedMatrixJacobianCompensatedBranchFairness20260921

#print axioms VPSP.R7FixedMatrixJacobianCompensatedBranchFairness20260921.integral_jacobianCompensatedKernel_eq_of_common_precision
#print axioms VPSP.R7FixedMatrixJacobianCompensatedBranchFairness20260921.jacobianCompensated_positiveBranchMass_eq_half
