import Research.NoiseSelectedRectification.P1IntrinsicTubeBudget
import Research.NoiseSelectedRectification.P1RadialIntrinsicGeometry
import Research.NoiseSelectedRectification.RadialTwistBalancedPhaseGeometry

/-!
# A factorwise Gaussian tube budget for the radial P1 witness

This module packages the genuinely geometric part of the positive
countable-circle family.  Physical annular separation supplies the normal
radius, the midpoint derivative supplies the normal lower scale, and the
Gaussian prior supplies the true circle-length-weighted tangential factor.
The resulting budget has a derived polynomial-Gaussian summable tail.

It is deliberately not a `GaussianTubeCertificate` for P1: a quantitative
nonlinear chart-envelope estimate and near-level-set coverage must still be
proved before an actual posterior family can consume this geometry.
-/

namespace VPSP.P1RadialGeometricBudget

open VPSP.P1IntrinsicTubeBudget
open VPSP.P1RadialIntrinsicGeometry
open VPSP.RadialTwistCausticRadiusSummability
open VPSP.RadialTwistBalancedPhaseGeometry

noncomputable section

/-- Factorwise geometry of the positive midpoint-caustic tail.  The
tangential quantity retains its physical radius factor and is neither a
posterior coefficient nor an assumed chart majorant. -/
def positiveCausticKernelGeometry {κ : ℝ} (hκ : 0 < κ) : GaussianTubeGeometry where
  normalRadius := positiveCausticGeometricTubeRadius κ
  normalJacobianLower := positiveCausticNormalScale κ
  weightedTangentialSize := fun n =>
    positiveCausticRadius κ n * Real.exp (-(positiveCausticRadiusSq κ n) / 2)
  overlapMultiplicity := fun _ => 1
  normalRadius_pos := positiveCausticGeometricTubeRadius_pos hκ
  normalJacobianLower_pos := positiveCausticNormalScale_pos hκ
  weightedTangentialSize_nonneg := fun n => mul_nonneg
    (positiveCausticRadius_pos hκ n).le (Real.exp_nonneg _)
  overlapMultiplicity_nonneg := fun _ => zero_le_one

/-- The composed intrinsic budget of the actual factorwise radial geometry. -/
def positiveCausticFullKernelBudget (κ : ℝ) (n : ℕ) : ℝ :=
  positiveCausticRadius κ n * Real.exp (-(positiveCausticRadiusSq κ n) / 2) /
    (positiveCausticGeometricTubeRadius κ n * positiveCausticNormalScale κ n)

theorem gaussianTubeBudget_positiveCausticKernelGeometry
    {κ : ℝ} (hκ : 0 < κ) (n : ℕ) :
    gaussianTubeBudget (positiveCausticKernelGeometry hκ) n =
      positiveCausticFullKernelBudget κ n := by
  simp [gaussianTubeBudget, positiveCausticKernelGeometry,
    positiveCausticFullKernelBudget]

/-- The actual tube radius and normal scale give a pointwise upper bound by
the source-first-moment Gaussian tail. -/
theorem norm_positiveCausticFullKernelBudget_le
    {κ : ℝ} (hκ : 0 < κ) (n : ℕ) :
    ‖positiveCausticFullKernelBudget κ n‖ ≤
      (positiveCausticRadius κ n *
        Real.exp (-(positiveCausticRadiusSq κ n) / 2)) /
        (Real.pi / (8 * (1 + Real.pi / (4 * κ)))) := by
  let C : ℝ := Real.pi / (8 * (1 + Real.pi / (4 * κ)))
  let D : ℝ := positiveCausticGeometricTubeRadius κ n * positiveCausticNormalScale κ n
  have hC : 0 < C := by
    dsimp [C]
    positivity
  have hD : 0 < D := by
    dsimp [D]
    exact mul_pos (positiveCausticGeometricTubeRadius_pos hκ n)
      (positiveCausticNormalScale_pos hκ n)
  have hCD : C ≤ D := by
    simpa [C, D] using positiveCausticTubeRadius_mul_normalScale_ge hκ n
  have hnum : 0 ≤ positiveCausticRadius κ n *
      Real.exp (-(positiveCausticRadiusSq κ n) / 2) :=
    mul_nonneg (positiveCausticRadius_pos hκ n).le (Real.exp_nonneg _)
  have hbound :
      (positiveCausticRadius κ n * Real.exp (-(positiveCausticRadiusSq κ n) / 2)) / D ≤
        (positiveCausticRadius κ n * Real.exp (-(positiveCausticRadiusSq κ n) / 2)) / C :=
    div_le_div_of_nonneg_left hnum hC hCD
  rw [show ‖positiveCausticFullKernelBudget κ n‖ =
      positiveCausticFullKernelBudget κ n by
        exact Real.norm_of_nonneg (by
          unfold positiveCausticFullKernelBudget
          exact div_nonneg hnum hD.le)]
  simpa [positiveCausticFullKernelBudget, C, D] using hbound

/-- The complete factorwise radial budget is summable.  The proof consumes
the independently established Gaussian source-first-moment theorem, so the
circle-length factor remains explicit instead of being hidden in a learned or
posterior coefficient. -/
theorem summable_gaussianTubeBudget_positiveCausticKernelGeometry
    {κ : ℝ} (hκ : 0 < κ) :
    Summable (gaussianTubeBudget (positiveCausticKernelGeometry hκ)) := by
  let C : ℝ := Real.pi / (8 * (1 + Real.pi / (4 * κ)))
  have hmajorant : Summable (fun n : ℕ =>
      (positiveCausticRadius κ n *
        Real.exp (-(positiveCausticRadiusSq κ n) / 2)) / C) := by
    simpa [positiveCausticRadius] using
      (summable_sqrt_positiveCausticRadiusSq_mul_exp_half hκ).div_const C
  apply hmajorant.of_norm_bounded
  intro n
  rw [gaussianTubeBudget_positiveCausticKernelGeometry hκ]
  simpa [C] using norm_positiveCausticFullKernelBudget_le hκ n

end

end VPSP.P1RadialGeometricBudget

#print axioms VPSP.P1RadialGeometricBudget.gaussianTubeBudget_positiveCausticKernelGeometry
#print axioms VPSP.P1RadialGeometricBudget.norm_positiveCausticFullKernelBudget_le
#print axioms VPSP.P1RadialGeometricBudget.summable_gaussianTubeBudget_positiveCausticKernelGeometry
