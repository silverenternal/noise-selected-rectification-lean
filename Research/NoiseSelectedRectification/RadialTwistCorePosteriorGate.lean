import Research.NoiseSelectedRectification.RadialTwistCoreInverse
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Core posterior denominator gate for the radial twist

This module records the strongest density-side conclusion supplied by the
LC2 core construction without silently promoting a core inverse to a global
inverse.  On the exact image of the radial core it proves:

* the determinant-weighted restricted Lebesgue measure obeys the exact
  change-of-variables identity;
* the Jacobian denominator evaluated through the core inverse is uniformly
  separated from zero; and
* division by that denominator has an explicit amplification bound.

These are prerequisites for a posterior-density or Ornstein--Uhlenbeck heat
quotient argument.  They are not such an argument: source points outside the
core may also map into the controlled image, and their contribution is not
removed by any theorem below.
-/

namespace VPSP.RadialTwistCorePosteriorGate

open Set MeasureTheory
open VPSP.GaussianRadialTwist
open VPSP.RadialTwistCoreJacobian
open VPSP.RadialTwistCoreInjectivity
open VPSP.RadialTwistCoreInverse

noncomputable section

local instance : Measure.IsAddHaarMeasure volume (G := ℝ × ℝ) :=
  Measure.prod.instIsAddHaarMeasure _ _

/-- The radial core is a measurable sublevel set. -/
theorem measurableSet_radialCore (κ α : ℝ) :
    MeasurableSet (radialCore κ α) := by
  unfold radialCore
  apply measurableSet_le
  · unfold radiusSquared
    fun_prop
  · fun_prop

/-- Exact change of variables on the restricted core.  The source measure is
weighted by the absolute Jacobian determinant; this theorem does not identify
the pushforward of an unweighted Gaussian law. -/
theorem map_core_withDensity_abs_det_eq_restrict_image
    {κ α t : ℝ}
    (hκ : κ ≠ 0)
    (hκsmall : 4 * |κ| ≤ α)
    (hα : α < 1 / 18)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Measure.map (straightInterpolation κ t)
        ((volume.restrict (radialCore κ α)).withDensity
          (fun z => ENNReal.ofReal
            |(straightInterpolationDerivative κ t z).det|)) =
      volume.restrict (radialCoreImage κ α t) := by
  unfold radialCoreImage
  exact map_withDensity_abs_det_fderiv_eq_addHaar volume
    (measurableSet_radialCore κ α).nullMeasurableSet
    (fun z _ => (hasFDerivAt_straightInterpolation κ t z).hasFDerivWithinAt)
    (straightInterpolation_injectiveOn_radialCore hκ hκsmall hα ht0 ht1)

/-- Integral form of the exact core change-of-variables identity. -/
theorem lintegral_core_image_eq_lintegral_abs_det_mul
    {κ α t : ℝ}
    (hκ : κ ≠ 0)
    (hκsmall : 4 * |κ| ≤ α)
    (hα : α < 1 / 18)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (g : ℝ × ℝ → ENNReal) :
    ∫⁻ y in radialCoreImage κ α t, g y ∂volume =
      ∫⁻ z in radialCore κ α,
        ENNReal.ofReal |(straightInterpolationDerivative κ t z).det| *
          g (straightInterpolation κ t z) ∂volume := by
  unfold radialCoreImage
  exact lintegral_image_eq_lintegral_abs_det_fderiv_mul
    volume (measurableSet_radialCore κ α)
    (fun z _ => (hasFDerivAt_straightInterpolation κ t z).hasFDerivWithinAt)
    (straightInterpolation_injectiveOn_radialCore hκ hκsmall hα ht0 ht1) g

/-- The image-side change-of-variables denominator obtained by evaluating the
Jacobian at the exact core inverse.  Values outside `radialCoreImage` have no
claimed density interpretation. -/
def coreJacobianDenominator (κ α t : ℝ) (y : ℝ × ℝ) : ℝ :=
  |(straightInterpolationDerivative κ t
      (straightInterpolationCoreInverse κ α t y)).det|

/-- Uniform two-sided denominator gate on the exact core image. -/
theorem coreJacobianDenominator_bounds
    {κ α t : ℝ}
    (hκ : κ ≠ 0)
    (hκsmall : 4 * |κ| ≤ α)
    (hα : α < 1 / 18)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {y : ℝ × ℝ} (hy : y ∈ radialCoreImage κ α t) :
    1 - 3 * α / 2 ≤ coreJacobianDenominator κ α t y ∧
      coreJacobianDenominator κ α t y ≤ 1 + 3 * α / 2 := by
  have hmem := straightInterpolationCoreInverse_mem_core hy
  have hαle : α ≤ 1 := by linarith
  have hclose := straightInterpolationDerivative_det_sub_one_abs_le_on_core
    hκ hκsmall hmem hαle ht0 ht1
  have hdetpos := straightInterpolationDerivative_det_pos_on_core
    hκ hκsmall hmem (by linarith : α < 2 / 3) ht0 ht1
  unfold coreJacobianDenominator
  rw [abs_of_pos hdetpos]
  constructor <;> nlinarith [abs_le.mp hclose]

/-- The image-side denominator is strictly positive. -/
theorem coreJacobianDenominator_pos
    {κ α t : ℝ}
    (hκ : κ ≠ 0)
    (hκsmall : 4 * |κ| ≤ α)
    (hα : α < 1 / 18)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {y : ℝ × ℝ} (hy : y ∈ radialCoreImage κ α t) :
    0 < coreJacobianDenominator κ α t y := by
  have hbound := (coreJacobianDenominator_bounds
    hκ hκsmall hα ht0 ht1 hy).1
  nlinarith

/-- Reciprocal amplification is controlled by the explicit determinant
margin. -/
theorem coreJacobianDenominator_inv_le
    {κ α t : ℝ}
    (hκ : κ ≠ 0)
    (hκsmall : 4 * |κ| ≤ α)
    (hα : α < 1 / 18)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {y : ℝ × ℝ} (hy : y ∈ radialCoreImage κ α t) :
    (coreJacobianDenominator κ α t y)⁻¹ ≤ (1 - 3 * α / 2)⁻¹ := by
  have hmargin : 0 < 1 - 3 * α / 2 := by nlinarith
  simpa [one_div] using one_div_le_one_div_of_le hmargin
    (coreJacobianDenominator_bounds hκ hκsmall hα ht0 ht1 hy).1

/-- Minimal quotient gate.  This is purely the Jacobian-denominator part of a
future posterior/OU heat quotient estimate; it deliberately makes no claim
about the numerator or about contributions from outside the core. -/
theorem abs_div_coreJacobianDenominator_le
    {κ α t q : ℝ}
    (hκ : κ ≠ 0)
    (hκsmall : 4 * |κ| ≤ α)
    (hα : α < 1 / 18)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {y : ℝ × ℝ} (hy : y ∈ radialCoreImage κ α t) :
    |q / coreJacobianDenominator κ α t y| ≤
      (1 - 3 * α / 2)⁻¹ * |q| := by
  have hdenpos := coreJacobianDenominator_pos hκ hκsmall hα ht0 ht1 hy
  rw [abs_div, abs_of_pos hdenpos, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left
    (coreJacobianDenominator_inv_le hκ hκsmall hα ht0 ht1 hy)
    (abs_nonneg q) |>.trans_eq (mul_comm _ _)

end

end VPSP.RadialTwistCorePosteriorGate

#print axioms VPSP.RadialTwistCorePosteriorGate.map_core_withDensity_abs_det_eq_restrict_image
#print axioms VPSP.RadialTwistCorePosteriorGate.lintegral_core_image_eq_lintegral_abs_det_mul
#print axioms VPSP.RadialTwistCorePosteriorGate.coreJacobianDenominator_bounds
#print axioms VPSP.RadialTwistCorePosteriorGate.abs_div_coreJacobianDenominator_le
