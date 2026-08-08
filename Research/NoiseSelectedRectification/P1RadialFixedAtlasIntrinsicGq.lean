import Research.NoiseSelectedRectification.P1RadialFixedAtlasSourceDistortion
import Research.NoiseSelectedRectification.RadialTwistMidpointOneCircleFullNormal

/-!
# Conservative `pi / J` complexity for the radial fixed atlas

The fixed-atlas witness already has a summable source--chart complexity
budget. This file compares it to the project's explicit radial candidate for
the fibre `pi/J` coefficient. Its normal-window costs use the certified radial
lower scale, so this is a conservative sufficient `G_q`-type check rather
than an unproved assertion that the lower scale equals the exact smallest
singular value or that a general nonlinear coarea identity has been Lean
formalized.

The result is deliberately restricted to the explicit radial family.  It
does not claim that an arbitrary clean fibre supplies a nonlinear coarea
disintegration; that remains the general O2 bridge.
-/

namespace VPSP.P1RadialFixedAtlasIntrinsicGq

open VPSP.P1RadialFixedAtlasGeometry
open VPSP.P1RadialFixedAtlasQuantitativeRemainder
open VPSP.P1RadialFixedAtlasSourceDistortion
open VPSP.P1RadialIntrinsicGeometry
open VPSP.RadialTwistCausticRadiusSummability
open VPSP.RadialTwistMidpointOneCircleFullNormal

noncomputable section

/-- A conservative radial specialization of the displayed intrinsic `G_q`
term. The first factor is the explicit radial Gaussian-over-normal-derivative
candidate coefficient from `RadialTwistCausticRadiusSummability`; the
remaining factors use literal effective-tube distortion and certified lower-scale
physical/rescaled window costs. -/
def positiveCausticFixedAtlasIntrinsicGqTerm (q n : ℕ) : ℝ :=
  positiveCausticGaussianCoefficient Real.pi n *
    positiveCausticFixedAtlasSourceChartDistortion n *
      (1 + (positiveCausticFixedAtlasNormalRadius n)⁻¹ ^ q +
        ((positiveCausticFixedAtlasRemainderConstant n + 1) /
          positiveCausticNormalScale Real.pi n) ^ q +
        ((positiveCausticFixedAtlasRemainderConstant n + 1) /
          (positiveCausticNormalScale Real.pi n) ^ 2) ^ q)

private theorem positiveCausticFixedAtlas_complexityCost_nonneg (q n : ℕ) :
    0 ≤ 1 + (positiveCausticFixedAtlasNormalRadius n)⁻¹ ^ q +
      ((positiveCausticFixedAtlasRemainderConstant n + 1) /
        positiveCausticNormalScale Real.pi n) ^ q +
      ((positiveCausticFixedAtlasRemainderConstant n + 1) /
        (positiveCausticNormalScale Real.pi n) ^ 2) ^ q := by
  have hradius : 0 ≤ (positiveCausticFixedAtlasNormalRadius n)⁻¹ :=
    inv_nonneg.mpr (positiveCausticFixedAtlasNormalRadius_pos n).le
  have hnumerator : 0 ≤ positiveCausticFixedAtlasRemainderConstant n + 1 := by
    linarith [positiveCausticFixedAtlasRemainderConstant_nonneg n]
  have hscale : 0 < positiveCausticNormalScale Real.pi n :=
    positiveCausticNormalScale_pos Real.pi_pos n
  have hphysical : 0 ≤ (positiveCausticFixedAtlasRemainderConstant n + 1) /
      positiveCausticNormalScale Real.pi n :=
    div_nonneg hnumerator hscale.le
  have hrescaled : 0 ≤ (positiveCausticFixedAtlasRemainderConstant n + 1) /
      (positiveCausticNormalScale Real.pi n) ^ 2 :=
    div_nonneg hnumerator (sq_nonneg _)
  positivity

private theorem positiveCausticGaussianCoefficient_nonneg_pi (n : ℕ) :
    0 ≤ positiveCausticGaussianCoefficient Real.pi n := by
  unfold positiveCausticGaussianCoefficient
  have hR : 0 < positiveCausticRadiusSq Real.pi n := by
    linarith [positiveCausticRadiusSq_ge_four Real.pi_pos n]
  have hsqrt : 0 < Real.sqrt (positiveCausticRadiusSq Real.pi n) :=
    Real.sqrt_pos.2 hR
  exact div_nonneg (Real.exp_nonneg _) (mul_nonneg Real.pi_pos.le hsqrt.le)

/-- The radial candidate fibre coefficient is bounded by the Gaussian
source--circle factor used by the independently derived chart budget. This
comparison uses the exact positive circle radius and is not a new summability
assumption. -/
theorem positiveCausticGaussianCoefficient_le_sourceCircleFactor (n : ℕ) :
    positiveCausticGaussianCoefficient Real.pi n ≤
      positiveCausticRadius Real.pi n *
        Real.exp (-(positiveCausticRadiusSq Real.pi n) / 2) := by
  let r := positiveCausticRadius Real.pi n
  let R := positiveCausticRadiusSq Real.pi n
  have hr : 0 < r := by
    simpa [r] using positiveCausticRadius_pos Real.pi_pos n
  have hr2 : 4 ≤ r ^ 2 := by
    rw [show r ^ 2 = R by simpa [r, R] using positiveCausticRadius_sq Real.pi_pos n]
    simpa [R] using positiveCausticRadiusSq_ge_four Real.pi_pos n
  have hsqrt : Real.sqrt R = r := by
    rw [← show r ^ 2 = R by simpa [r, R] using positiveCausticRadius_sq Real.pi_pos n]
    rw [Real.sqrt_sq_eq_abs, abs_of_pos hr]
  have hpiR : 1 ≤ Real.pi * r ^ 2 := by
    have hfourpi : 1 ≤ 4 * Real.pi := by nlinarith [Real.pi_gt_three]
    calc
      1 ≤ 4 * Real.pi := hfourpi
      _ ≤ r ^ 2 * Real.pi := mul_le_mul_of_nonneg_right hr2 Real.pi_pos.le
      _ = Real.pi * r ^ 2 := by ring
  have hexp : 0 ≤ Real.exp (-R / 2) := Real.exp_nonneg _
  have hden : 0 < Real.pi * r := mul_pos Real.pi_pos hr
  change Real.exp (-R / 2) / (Real.pi * Real.sqrt R) ≤
    r * Real.exp (-R / 2)
  rw [hsqrt]
  apply (div_le_iff₀ hden).2
  calc
    Real.exp (-R / 2) = 1 * Real.exp (-R / 2) := by ring
    _ ≤ (Real.pi * r ^ 2) * Real.exp (-R / 2) :=
      mul_le_mul_of_nonneg_right hpiR hexp
    _ = (r * Real.exp (-R / 2)) * (Real.pi * r) := by ring

/-- The fully integrated limiting profile used by the radial posterior is a
fixed positive normalization multiple of the radial geometric coefficient.
This is an exact algebraic bridge between the actual one-circle profile
calculation and the coefficient used below; it does not invoke a general
coarea theorem. -/
theorem oneCircleFullTubeCoefficient_eq_positiveCausticGaussianCoefficient
    (n : ℕ) :
    oneCircleFullTubeCoefficient Real.pi
        (Real.sqrt (positiveCausticRadiusSq Real.pi n)) =
      (Real.sqrt (2 * Real.pi) / Real.pi) *
        positiveCausticGaussianCoefficient Real.pi n := by
  have hR : 0 < positiveCausticRadiusSq Real.pi n := by
    linarith [positiveCausticRadiusSq_ge_four Real.pi_pos n]
  have hr : 0 < Real.sqrt (positiveCausticRadiusSq Real.pi n) :=
    Real.sqrt_pos.2 hR
  rw [oneCircleFullTubeCoefficient_eq_candidate Real.pi_pos hr]
  unfold candidateOneCircleCoefficient positiveCausticGaussianCoefficient
  rw [Real.sq_sqrt hR.le]
  field_simp [Real.pi_ne_zero, ne_of_gt hr]

/-- Every explicit radial intrinsic term is controlled by the previously
derived source--chart budget.  The proof keeps the `pi/J` coefficient,
distortion, and coupled window costs as separate factors until the final
comparison. -/
theorem positiveCausticFixedAtlasIntrinsicGqTerm_le_sourceChartBudget
    (q n : ℕ) :
    positiveCausticFixedAtlasIntrinsicGqTerm q n ≤
      positiveCausticFixedAtlasSourceChartComplexityBudget q n := by
  have hcoefficient := positiveCausticGaussianCoefficient_le_sourceCircleFactor n
  have hdistortion : 0 ≤ positiveCausticFixedAtlasSourceChartDistortion n :=
    le_trans zero_le_one (one_le_positiveCausticFixedAtlasSourceChartDistortion n)
  have hcost := positiveCausticFixedAtlas_complexityCost_nonneg q n
  unfold positiveCausticFixedAtlasIntrinsicGqTerm
    positiveCausticFixedAtlasSourceChartComplexityBudget
  calc
    positiveCausticGaussianCoefficient Real.pi n *
          positiveCausticFixedAtlasSourceChartDistortion n *
        (1 + (positiveCausticFixedAtlasNormalRadius n)⁻¹ ^ q +
          ((positiveCausticFixedAtlasRemainderConstant n + 1) /
            positiveCausticNormalScale Real.pi n) ^ q +
          ((positiveCausticFixedAtlasRemainderConstant n + 1) /
            (positiveCausticNormalScale Real.pi n) ^ 2) ^ q) =
        positiveCausticGaussianCoefficient Real.pi n *
          (positiveCausticFixedAtlasSourceChartDistortion n *
            (1 + (positiveCausticFixedAtlasNormalRadius n)⁻¹ ^ q +
              ((positiveCausticFixedAtlasRemainderConstant n + 1) /
                positiveCausticNormalScale Real.pi n) ^ q +
              ((positiveCausticFixedAtlasRemainderConstant n + 1) /
                (positiveCausticNormalScale Real.pi n) ^ 2) ^ q)) := by ring
    _ ≤ (positiveCausticRadius Real.pi n *
          Real.exp (-(positiveCausticRadiusSq Real.pi n) / 2)) *
          (positiveCausticFixedAtlasSourceChartDistortion n *
            (1 + (positiveCausticFixedAtlasNormalRadius n)⁻¹ ^ q +
              ((positiveCausticFixedAtlasRemainderConstant n + 1) /
                positiveCausticNormalScale Real.pi n) ^ q +
              ((positiveCausticFixedAtlasRemainderConstant n + 1) /
                (positiveCausticNormalScale Real.pi n) ^ 2) ^ q)) :=
      mul_le_mul_of_nonneg_right hcoefficient (mul_nonneg hdistortion hcost)
    _ = positiveCausticFixedAtlasSourceChartDistortion n *
        (positiveCausticRadius Real.pi n *
          Real.exp (-(positiveCausticRadiusSq Real.pi n) / 2)) *
        (1 + (positiveCausticFixedAtlasNormalRadius n)⁻¹ ^ q +
          ((positiveCausticFixedAtlasRemainderConstant n + 1) /
            positiveCausticNormalScale Real.pi n) ^ q +
          ((positiveCausticFixedAtlasRemainderConstant n + 1) /
            (positiveCausticNormalScale Real.pi n) ^ 2) ^ q) := by ring

/-- The conservative `pi/J` intrinsic complexity is summable on the positive
fixed radial atlas. Summability is *derived* by comparison with the
source--chart geometry, not entered as a branch-envelope hypothesis. -/
theorem summable_positiveCausticFixedAtlasIntrinsicGqTerm (q : ℕ) :
    Summable (positiveCausticFixedAtlasIntrinsicGqTerm q) := by
  apply (summable_positiveCausticFixedAtlasSourceChartComplexityBudget q).of_nonneg_of_le
  · intro n
    unfold positiveCausticFixedAtlasIntrinsicGqTerm
    exact mul_nonneg
      (mul_nonneg (positiveCausticGaussianCoefficient_nonneg_pi n)
        (le_trans zero_le_one (one_le_positiveCausticFixedAtlasSourceChartDistortion n)))
      (positiveCausticFixedAtlas_complexityCost_nonneg q n)
  · intro n
    exact positiveCausticFixedAtlasIntrinsicGqTerm_le_sourceChartBudget q n

/-- The same conservative geometric complexity controls the actual
one-circle limiting posterior coefficient, up to its fixed Gaussian
normalization. This makes clear that the comparison is compatible with the
already verified radial posterior profile, while remaining independent of a
general clean-fibre coarea statement. -/
def positiveCausticFixedAtlasFullTubeIntrinsicGqTerm (q n : ℕ) : ℝ :=
  oneCircleFullTubeCoefficient Real.pi
      (Real.sqrt (positiveCausticRadiusSq Real.pi n)) *
    positiveCausticFixedAtlasSourceChartDistortion n *
      (1 + (positiveCausticFixedAtlasNormalRadius n)⁻¹ ^ q +
        ((positiveCausticFixedAtlasRemainderConstant n + 1) /
          positiveCausticNormalScale Real.pi n) ^ q +
        ((positiveCausticFixedAtlasRemainderConstant n + 1) /
          (positiveCausticNormalScale Real.pi n) ^ 2) ^ q)

theorem summable_positiveCausticFixedAtlasFullTubeIntrinsicGqTerm (q : ℕ) :
    Summable (positiveCausticFixedAtlasFullTubeIntrinsicGqTerm q) := by
  have hscaled := (summable_positiveCausticFixedAtlasIntrinsicGqTerm q).mul_left
    (Real.sqrt (2 * Real.pi) / Real.pi)
  apply hscaled.congr
  intro n
  unfold positiveCausticFixedAtlasFullTubeIntrinsicGqTerm
    positiveCausticFixedAtlasIntrinsicGqTerm
  rw [oneCircleFullTubeCoefficient_eq_positiveCausticGaussianCoefficient n]
  ring

end

end VPSP.P1RadialFixedAtlasIntrinsicGq

#print axioms VPSP.P1RadialFixedAtlasIntrinsicGq.positiveCausticGaussianCoefficient_le_sourceCircleFactor
#print axioms VPSP.P1RadialFixedAtlasIntrinsicGq.oneCircleFullTubeCoefficient_eq_positiveCausticGaussianCoefficient
#print axioms VPSP.P1RadialFixedAtlasIntrinsicGq.positiveCausticFixedAtlasIntrinsicGqTerm_le_sourceChartBudget
#print axioms VPSP.P1RadialFixedAtlasIntrinsicGq.summable_positiveCausticFixedAtlasIntrinsicGqTerm
#print axioms VPSP.P1RadialFixedAtlasIntrinsicGq.summable_positiveCausticFixedAtlasFullTubeIntrinsicGqTerm
