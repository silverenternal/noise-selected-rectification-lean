import Research.NoiseSelectedRectification.RadialTwistCorePosteriorGate
import Research.NoiseSelectedRectification.GaussianRadialTwistProbability

/-!
# Restricted Gaussian core pushforward

This module proves the exact Radon--Nikodym formula for the contribution of
the standard Gaussian source restricted to the radial core.  The inverse is
used only on the exact core image, where it is Lipschitz and hence measurable.

The result is deliberately not a formula for the full Gaussian pushforward:
source points outside the core may map into the same image and contribute an
additional nonnegative measure.
-/

namespace VPSP.RadialTwistCorePushforward

open Set MeasureTheory
open scoped ENNReal NNReal
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.GaussianRadialTwistProbability
open VPSP.RadialTwistCoreJacobian
open VPSP.RadialTwistCoreInjectivity
open VPSP.RadialTwistCoreInverse
open VPSP.RadialTwistCorePosteriorGate

noncomputable section

local instance : Measure.IsAddHaarMeasure volume (G := ℝ × ℝ) :=
  Measure.prod.instIsAddHaarMeasure _ _

/-- The exact image of the core is measurable. -/
theorem measurableSet_radialCoreImage {κ α t : ℝ}
    (hκ : κ ≠ 0)
    (hκsmall : 4 * |κ| ≤ α)
    (hα : α < 1 / 18)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    MeasurableSet (radialCoreImage κ α t) := by
  unfold radialCoreImage
  exact measurable_image_of_fderivWithin (measurableSet_radialCore κ α)
    (fun z _ => (hasFDerivAt_straightInterpolation κ t z).hasFDerivWithinAt)
    (straightInterpolation_injectiveOn_radialCore hκ hκsmall hα ht0 ht1)

/-- The chosen core inverse is quantitatively Lipschitz on the exact image. -/
theorem straightInterpolationCoreInverse_lipschitzOn {κ α t : ℝ}
    (hκ : κ ≠ 0)
    (hκsmall : 4 * |κ| ≤ α)
    (hα : α < 1 / 18)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    LipschitzOnWith ⟨(1 - 18 * α)⁻¹, inv_nonneg.mpr (by linarith)⟩
      (straightInterpolationCoreInverse κ α t) (radialCoreImage κ α t) := by
  rw [lipschitzOnWith_iff_norm_sub_le]
  intro u hu v hv
  change ‖straightInterpolationCoreInverse κ α t u -
      straightInterpolationCoreInverse κ α t v‖ ≤
    (1 - 18 * α)⁻¹ * ‖u - v‖
  simpa [norm_sub_rev] using
    straightInterpolationCoreInverse_lipschitz_on_image
      hκ hκsmall hα ht0 ht1 hv hu

/-- In particular, the inverse is continuous on its mathematically valid domain. -/
theorem straightInterpolationCoreInverse_continuousOn {κ α t : ℝ}
    (hκ : κ ≠ 0)
    (hκsmall : 4 * |κ| ≤ α)
    (hα : α < 1 / 18)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ContinuousOn (straightInterpolationCoreInverse κ α t)
      (radialCoreImage κ α t) :=
  (straightInterpolationCoreInverse_lipschitzOn
    hκ hκsmall hα ht0 ht1).continuousOn

/-- Candidate image density of the restricted Gaussian core contribution. -/
def coreGaussianPushforwardDensity (κ α t : ℝ) (y : ℝ × ℝ) : ENNReal :=
  standardGaussianDensity (straightInterpolationCoreInverse κ α t y) /
    ENNReal.ofReal (coreJacobianDenominator κ α t y)

/-- The candidate density is measurable relative to the exact image. -/
theorem coreGaussianPushforwardDensity_aemeasurable {κ α t : ℝ}
    (hκ : κ ≠ 0)
    (hκsmall : 4 * |κ| ≤ α)
    (hα : α < 1 / 18)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    AEMeasurable (coreGaussianPushforwardDensity κ α t)
      (volume.restrict (radialCoreImage κ α t)) := by
  have himage := measurableSet_radialCoreImage hκ hκsmall hα ht0 ht1
  have hinverse : AEMeasurable (straightInterpolationCoreInverse κ α t)
      (volume.restrict (radialCoreImage κ α t)) :=
    (straightInterpolationCoreInverse_continuousOn
      hκ hκsmall hα ht0 ht1).aemeasurable himage
  have hnum := standardGaussianDensity_measurable.comp_aemeasurable hinverse
  have hJacobian : Continuous (fun z : ℝ × ℝ =>
      |(straightInterpolationDerivative κ t z).det|) := by
    rw [show (fun z : ℝ × ℝ => |(straightInterpolationDerivative κ t z).det|) =
        fun z => |1 + t * (1 - t) * (affineJacobianTrace κ z - 2)| by
      funext z
      rw [straightInterpolationDerivative_det]]
    unfold affineJacobianTrace affineProfile radiusSquared
    fun_prop
  have hdenominator : AEMeasurable
      (fun y => coreJacobianDenominator κ α t y)
      (volume.restrict (radialCoreImage κ α t)) := by
    unfold coreJacobianDenominator
    exact hJacobian.measurable.comp_aemeasurable hinverse
  exact hnum.fun_div hdenominator.ennreal_ofReal

/-- The restricted density is finite almost everywhere; the denominator
cannot vanish on the exact core image. -/
theorem coreGaussianPushforwardDensity_lt_top_ae {κ α t : ℝ}
    (hκ : κ ≠ 0)
    (hκsmall : 4 * |κ| ≤ α)
    (hα : α < 1 / 18)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∀ᵐ y ∂volume.restrict (radialCoreImage κ α t),
      coreGaussianPushforwardDensity κ α t y < ∞ := by
  filter_upwards [ae_restrict_mem
    (measurableSet_radialCoreImage hκ hκsmall hα ht0 ht1)] with y hy
  apply (ENNReal.div_ne_top ENNReal.ofReal_ne_top ?_).lt_top
  exact ne_of_gt (ENNReal.ofReal_pos.mpr
    (coreJacobianDenominator_pos hκ hκsmall hα ht0 ht1 hy))

/-- Integral change-of-variables formula after exact cancellation of the
Jacobian at the core inverse. -/
theorem lintegral_coreGaussianPushforwardDensity
    {κ α t : ℝ}
    (hκ : κ ≠ 0)
    (hκsmall : 4 * |κ| ≤ α)
    (hα : α < 1 / 18)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (g : ℝ × ℝ → ENNReal) :
    ∫⁻ y in radialCoreImage κ α t,
        coreGaussianPushforwardDensity κ α t y * g y ∂volume =
      ∫⁻ z in radialCore κ α,
        standardGaussianDensity z * g (straightInterpolation κ t z) ∂volume := by
  rw [lintegral_core_image_eq_lintegral_abs_det_mul
    hκ hκsmall hα ht0 ht1]
  apply setLIntegral_congr_fun (measurableSet_radialCore κ α)
  intro z hz
  have hleft := straightInterpolationCoreInverse_left
    hκ hκsmall hα ht0 ht1 hz
  have hdetpos := straightInterpolationDerivative_det_pos_on_core
    hκ hκsmall hz (by linarith : α < 2 / 3) ht0 ht1
  have hJ0 : ENNReal.ofReal
      |(straightInterpolationDerivative κ t z).det| ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr (abs_pos.mpr (ne_of_gt hdetpos)))
  change ENNReal.ofReal |(straightInterpolationDerivative κ t z).det| *
      (coreGaussianPushforwardDensity κ α t (straightInterpolation κ t z) *
        g (straightInterpolation κ t z)) =
    standardGaussianDensity z * g (straightInterpolation κ t z)
  unfold coreGaussianPushforwardDensity coreJacobianDenominator
  rw [hleft]
  calc
    ENNReal.ofReal |(straightInterpolationDerivative κ t z).det| *
          (standardGaussianDensity z /
            ENNReal.ofReal |(straightInterpolationDerivative κ t z).det| *
              g (straightInterpolation κ t z)) =
        (ENNReal.ofReal |(straightInterpolationDerivative κ t z).det| *
          (standardGaussianDensity z /
            ENNReal.ofReal |(straightInterpolationDerivative κ t z).det|)) *
              g (straightInterpolation κ t z) := by ac_rfl
    _ = standardGaussianDensity z * g (straightInterpolation κ t z) := by
      rw [ENNReal.mul_div_cancel hJ0 ENNReal.ofReal_ne_top]

theorem measurable_straightInterpolation (κ t : ℝ) :
    Measurable (straightInterpolation κ t) :=
  (continuous_iff_continuousAt.mpr fun z =>
    (hasFDerivAt_straightInterpolation κ t z).continuousAt).measurable

/-- Test-function form of the restricted Gaussian pushforward identity. -/
theorem lintegral_coreGaussian_pushforward_eq
    {κ α t : ℝ}
    (hκ : κ ≠ 0)
    (hκsmall : 4 * |κ| ≤ α)
    (hα : α < 1 / 18)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {g : ℝ × ℝ → ENNReal} (hg : Measurable g) :
    ∫⁻ y, g y ∂Measure.map (straightInterpolation κ t)
        (standardGaussianMeasure.restrict (radialCore κ α)) =
      ∫⁻ y in radialCoreImage κ α t,
        coreGaussianPushforwardDensity κ α t y * g y ∂volume := by
  rw [lintegral_map hg (measurable_straightInterpolation κ t)]
  unfold standardGaussianMeasure
  rw [restrict_withDensity (measurableSet_radialCore κ α)]
  change (∫⁻ z, (g ∘ straightInterpolation κ t) z
      ∂(volume.restrict (radialCore κ α)).withDensity standardGaussianDensity) = _
  rw [lintegral_withDensity_eq_lintegral_mul₀
    standardGaussianDensity_measurable.aemeasurable
    ((hg.comp (measurable_straightInterpolation κ t)).aemeasurable)]
  exact (lintegral_coreGaussianPushforwardDensity
    hκ hκsmall hα ht0 ht1 g).symm

/-- Exact RN formula for the restricted core contribution:
`F_t♯(γ₂|core) = (Lebesgue|F_t(core)).withDensity (ρ ∘ F_t⁻¹ / |det DF_t ∘ F_t⁻¹|)`.

This theorem does not exclude an outside-core contribution on `F_t(core)` in
the pushforward of the full Gaussian measure. -/
theorem map_restrict_standardGaussian_eq_withDensity
    {κ α t : ℝ}
    (hκ : κ ≠ 0)
    (hκsmall : 4 * |κ| ≤ α)
    (hα : α < 1 / 18)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Measure.map (straightInterpolation κ t)
        (standardGaussianMeasure.restrict (radialCore κ α)) =
      (volume.restrict (radialCoreImage κ α t)).withDensity
        (coreGaussianPushforwardDensity κ α t) := by
  apply Measure.ext
  intro s hs
  let g : ℝ × ℝ → ENNReal := s.indicator 1
  have hg : Measurable g := measurable_const.indicator hs
  have hlin := lintegral_coreGaussian_pushforward_eq
    hκ hκsmall hα ht0 ht1 hg
  change _ = ((volume.restrict (radialCoreImage κ α t)).withDensity
    (coreGaussianPushforwardDensity κ α t)) s
  rw [← lintegral_indicator_one hs]
  rw [← lintegral_indicator_one hs]
  change (∫⁻ y, g y ∂Measure.map (straightInterpolation κ t)
      (standardGaussianMeasure.restrict (radialCore κ α))) =
    ∫⁻ y, g y ∂(volume.restrict (radialCoreImage κ α t)).withDensity
      (coreGaussianPushforwardDensity κ α t)
  rw [lintegral_withDensity_eq_lintegral_mul₀
    (coreGaussianPushforwardDensity_aemeasurable
      hκ hκsmall hα ht0 ht1) hg.aemeasurable]
  simpa [g] using hlin

end

end VPSP.RadialTwistCorePushforward

#print axioms VPSP.RadialTwistCorePushforward.measurableSet_radialCoreImage
#print axioms VPSP.RadialTwistCorePushforward.coreGaussianPushforwardDensity_aemeasurable
#print axioms VPSP.RadialTwistCorePushforward.lintegral_coreGaussianPushforwardDensity
#print axioms VPSP.RadialTwistCorePushforward.map_restrict_standardGaussian_eq_withDensity
