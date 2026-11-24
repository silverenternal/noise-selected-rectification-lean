import Research.NoiseSelectedRectification.R7AffineTiltedMatrixCOV
import Research.NoiseSelectedRectification.R7AffineBranchFixedMatrixPhaseBridge

/-!
# R7 branch-aware fixed-normal model

This module formalizes the finite-dimensional portion of equation (58) in the
R7 branch-fixed-matrix manuscript: each *retained sign* has its own invertible
normal matrix and its own affine centre.  It proves the exact, per-sign
weighted normal-coordinate integral identity.  The reciprocal determinant is
therefore a proved density weight, rather than an informal sign coefficient.

It does not construct the physical `(X,Y)` posterior, the nonlinear map
`F(X,Y)/ε`, or the `x ↦ sign x` disintegration.  Those steps additionally need
measurability, a branch allocation, and a parameter-dependent Fubini/COV
argument.
-/

namespace VPSP.R7BranchAwareFixedNormalModel20260923

open Matrix MeasureTheory
open VPSP.R7AffineBranchFixedMatrixPhaseBridge
open VPSP.R7AffineTiltedMatrixCOV
open VPSP.R7SquareMatrixGaussianIntegral

noncomputable section

/-- The two retained signs in the branch-fixed R7 model.  `true` denotes the
positive branch and `false` the negative branch. -/
abbrev SignBranch := Bool

/-- Fixed normal data for the two branches.  The common precision is retained
explicitly because equation (58) has one Gaussian precision after the fibre
coordinate change. -/
structure TwoSignFixedNormalModel (q : ℕ) where
  matrix : SignBranch → Matrix (Fin q) (Fin q) ℝ
  centre : SignBranch → EuclideanSpace ℝ (Fin q)
  precision : ℝ
  precision_pos : 0 < precision
  det_ne_zero : ∀ s, (matrix s).det ≠ 0

/-- The branchwise affine normal coordinate `w=A_s(y-c_s)`. -/
def normalCoordinate {q : ℕ} (M : TwoSignFixedNormalModel q)
    (s : SignBranch) (y : EuclideanSpace ℝ (Fin q)) : EuclideanSpace ℝ (Fin q) :=
  euclideanMatrixMap (M.matrix s) (y - M.centre s)

/-- The exact determinant factor in the per-sign coordinate density. -/
def branchWeight {q : ℕ} (M : TwoSignFixedNormalModel q) (s : SignBranch) : ℝ :=
  inverseDeterminantWeight (M.matrix s)

/-- The unnormalised physical normal density on one sign branch. -/
def branchNormalKernel {q : ℕ} (M : TwoSignFixedNormalModel q)
    (s : SignBranch) (y : EuclideanSpace ℝ (Fin q)) : ℝ :=
  affinePrecisionKernel (M.matrix s) M.precision (M.centre s) y

/-- Exact per-sign weighted density transport.  Testing the physical normal
kernel against any continuous observable of `w=A_s(y-c_s)` yields standard
Gaussian coordinate mass multiplied by `|det A_s|⁻¹`. -/
theorem integral_branchNormalKernel_normalCoordinate_eq
    {q : ℕ} (M : TwoSignFixedNormalModel q) (s : SignBranch)
    (h : EuclideanSpace ℝ (Fin q) → ℝ) (hh : Continuous h) :
    (∫ y : EuclideanSpace ℝ (Fin q),
      h (normalCoordinate M s y) * branchNormalKernel M s y) =
      branchWeight M s * ∫ w : EuclideanSpace ℝ (Fin q),
        h w * Real.exp (-(M.precision * ‖w‖ ^ 2) / 2) := by
  convert integral_affineEuclideanMatrixGaussian_pullbackTilt_eq h hh
    (M.matrix s) M.precision (M.centre s) (M.det_ne_zero s) using 1
  · congr 1
    funext y
    simp only [normalCoordinate, branchNormalKernel, affinePrecisionKernel]
    rw [norm_sq_euclideanMatrixMap_eq_gramEnergy]
  · rfl

/-- With the constant observable, the physical mass of a sign branch is the
common precision normalizer times its proved determinant weight. -/
theorem integral_branchNormalKernel_eq_commonNormalizer_mul_weight
    {q : ℕ} (M : TwoSignFixedNormalModel q) (s : SignBranch) :
    (∫ y : EuclideanSpace ℝ (Fin q), branchNormalKernel M s y) =
      commonPrecisionNormalizer q M.precision * branchWeight M s := by
  simpa [branchNormalKernel, normalCoordinate, branchWeight,
    affinePrecisionKernel] using
    (integral_affinePrecisionKernel_eq_commonNormalizer_mul_inverseDeterminantWeight
      (M.matrix s) M.precision_pos (M.det_ne_zero s) (M.centre s))

/-- Each retained sign has a strictly positive coordinate-density weight. -/
theorem branchWeight_pos {q : ℕ} (M : TwoSignFixedNormalModel q)
    (s : SignBranch) : 0 < branchWeight M s :=
  inverseDeterminantWeight_pos (M.matrix s) (M.det_ne_zero s)

/-- The normalized positive sign mass of the two physical normal kernels is
exactly the ratio of their reciprocal-determinant weights.  This is the
finite fixed-matrix sign law used by the manuscript; it is not yet the full
moving `x`-dependent posterior sign marginal. -/
theorem positive_branch_mass_eq_weight_ratio
    {q : ℕ} (M : TwoSignFixedNormalModel q) :
    (∫ y : EuclideanSpace ℝ (Fin q), branchNormalKernel M true y) /
      ((∫ y : EuclideanSpace ℝ (Fin q), branchNormalKernel M true y) +
       ∫ y : EuclideanSpace ℝ (Fin q), branchNormalKernel M false y) =
      branchWeight M true / (branchWeight M true + branchWeight M false) := by
  rw [integral_branchNormalKernel_eq_commonNormalizer_mul_weight,
    integral_branchNormalKernel_eq_commonNormalizer_mul_weight]
  have hcommon : 0 < commonPrecisionNormalizer q M.precision := by
    unfold commonPrecisionNormalizer
    exact div_pos (Real.rpow_pos_of_pos (mul_pos (by norm_num) Real.pi_pos) _)
      (pow_pos (Real.sqrt_pos.2 M.precision_pos) _)
  field_simp [ne_of_gt hcommon]

end
end VPSP.R7BranchAwareFixedNormalModel20260923

#print axioms VPSP.R7BranchAwareFixedNormalModel20260923.integral_branchNormalKernel_normalCoordinate_eq
#print axioms VPSP.R7BranchAwareFixedNormalModel20260923.integral_branchNormalKernel_eq_commonNormalizer_mul_weight
#print axioms VPSP.R7BranchAwareFixedNormalModel20260923.branchWeight_pos
#print axioms VPSP.R7BranchAwareFixedNormalModel20260923.positive_branch_mass_eq_weight_ratio
