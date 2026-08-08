import Research.NoiseSelectedRectification.RadialTwistCoreAnnulusDenominator
import Research.NoiseSelectedRectification.RadialTwistFixedWindowCenteredLimit

/-!
# Exact centred decomposition of the radial core quotient

This file joins the real local rescaling with the `ENNReal` core-denominator
split.  It proves an exact local-plus-annulus identity for the centred core
numerator.  No limiting argument is hidden in the algebra.
-/

namespace VPSP.RadialTwistCoreCenteredDecomposition

open Set MeasureTheory
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.RadialTwistCoreInjectivity
open VPSP.RadialTwistCoreInteriorMargin
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistPositiveNoisePosterior
open VPSP.RadialTwistPositiveNoiseNumerator
open VPSP.RadialTwistLocalCoreNumerator
open VPSP.RadialTwistLocalPosteriorRescaling
open VPSP.RadialTwistCoreAnnulusDenominator
open VPSP.TranslatedDilatedGaussianMass

noncomputable section

/-- The `ENNReal` local denominator and the real local denominator are the
same integral, with finiteness converted explicitly. -/
theorem localCorePosteriorDenominator_toReal_eq_real
    {c t : ℝ} (hc : 0 < c) (ht : t < 1)
    (κ : ℝ) (x0 : ℝ × ℝ) (R : ℝ) :
    (localCorePosteriorDenominator κ c t x0 R).toReal =
      localCorePosteriorDenominatorReal κ c (1 - t) x0 R := by
  let s := localBox x0 (1 - t) R
  let f : ℝ × ℝ → ENNReal := fun y =>
    posteriorAdditiveKernel c t (ouContractedInterpolation κ c t y)
      (ouContractedInterpolation κ c t x0)
  have hfmeas : AEMeasurable f (standardGaussianMeasure.restrict s) := by
    have hp : Measurable (fun y : ℝ × ℝ =>
        (c, (t, (ouContractedInterpolation κ c t y,
          ouContractedInterpolation κ c t x0)))) := by
      exact Measurable.prod measurable_const
        (Measurable.prod measurable_const
          (Measurable.prod (measurable_ouContractedInterpolation κ c t)
            measurable_const))
    exact (posteriorAdditiveKernel_measurable.comp hp).aemeasurable
  have hftop : ∀ᵐ y ∂standardGaussianMeasure.restrict s, f y < ⊤ := by
    filter_upwards with y
    unfold f posteriorAdditiveKernel additiveGaussianKernel
    exact ENNReal.ofReal_lt_top
  unfold localCorePosteriorDenominator localCorePosteriorDenominatorReal
  simp only [sub_sub_cancel]
  change (∫⁻ y in s, f y ∂standardGaussianMeasure).toReal =
    ∫ y in s, additiveGaussianKernelReal (ouPosteriorVariance c t)
      (ouContractedInterpolation κ c t y)
      (ouContractedInterpolation κ c t x0) ∂standardGaussianMeasure
  rw [← integral_toReal hfmeas hftop]
  apply integral_congr_ae
  filter_upwards with y
  unfold f posteriorAdditiveKernel additiveGaussianKernel
  rw [ENNReal.toReal_ofReal]
  unfold additiveGaussianKernelReal
  exact mul_nonneg
    (inv_pos.mpr (mul_pos (mul_pos (by norm_num) Real.pi_pos)
      (ouPosteriorVariance_pos hc ht))).le
    (Real.exp_pos _).le

/-- Exact real local-plus-annulus split of the actual core denominator. -/
theorem corePosteriorDenominatorReal_eq_local_add_annulus
    {κ α c t δ R : ℝ} {x0 : ℝ × ℝ}
    (hc : 0 < c) (ht : t < 1)
    (hδ : 0 < δ)
    (hmargin : radiusSquared x0 ≤ coreThreshold κ α - δ)
    (hR : 0 ≤ R)
    (hsafe : (1 - t) * R ≤ safeScaledRadius x0 δ) :
    (corePosteriorDenominator κ α c t
        (ouContractedInterpolation κ c t x0)).toReal =
      localCorePosteriorDenominatorReal κ c (1 - t) x0 R +
        (coreAnnulusDenominatorRemainder κ α c t x0 R).toReal := by
  have hsplit := corePosteriorDenominator_eq_local_add_annulus
    (c := c) ht hδ hmargin hR hsafe
  rw [hsplit]
  have hlocalTop : localCorePosteriorDenominator κ c t x0 R ≠ ⊤ := by
    have hle : localCorePosteriorDenominator κ c t x0 R ≤
        corePosteriorDenominator κ α c t
          (ouContractedInterpolation κ c t x0) := by
      rw [hsplit]
      exact le_add_right (by rfl)
    exact (hle.trans_lt (corePosteriorDenominator_lt_top hc ht _)).ne
  have hannTop : coreAnnulusDenominatorRemainder κ α c t x0 R ≠ ⊤ := by
    have hle : coreAnnulusDenominatorRemainder κ α c t x0 R ≤
        corePosteriorDenominator κ α c t
          (ouContractedInterpolation κ c t x0) := by
      rw [hsplit]
      exact le_add_left (by rfl)
    exact (hle.trans_lt (corePosteriorDenominator_lt_top hc ht _)).ne
  rw [ENNReal.toReal_add hlocalTop hannTop]
  rw [localCorePosteriorDenominator_toReal_eq_real hc ht]

/-- The normalized centred core defect is exactly the sum of the local
centred defect, the annular numerator, and the annular mass correction. -/
theorem normalized_coreCenteredDefect_eq_local_add_annulus
    {κ α c t δ R : ℝ} {x0 : ℝ × ℝ}
    (hc : 0 < c) (ht : t < 1)
    (hδ : 0 < δ)
    (hmargin : radiusSquared x0 ≤ coreThreshold κ α - δ)
    (hR : 0 ≤ R)
    (hsafe : (1 - t) * R ≤ safeScaledRadius x0 δ) :
    (corePosteriorDenominator κ α c t
        (ouContractedInterpolation κ c t x0)).toReal⁻¹ •
      (corePosteriorNumerator κ α c t
          (ouContractedInterpolation κ c t x0) -
        (corePosteriorDenominator κ α c t
          (ouContractedInterpolation κ c t x0)).toReal •
            terminalBaseDrift κ c x0) =
      (corePosteriorDenominator κ α c t
        (ouContractedInterpolation κ c t x0)).toReal⁻¹ •
        (localCorePosteriorNumerator κ c t x0 R -
          localCorePosteriorDenominatorReal κ c (1 - t) x0 R •
            terminalBaseDrift κ c x0) +
      (corePosteriorDenominator κ α c t
        (ouContractedInterpolation κ c t x0)).toReal⁻¹ •
          nonlocalCoreNumeratorRemainder κ α c t x0 R -
      ((corePosteriorDenominator κ α c t
        (ouContractedInterpolation κ c t x0)).toReal⁻¹ *
          (coreAnnulusDenominatorRemainder κ α c t x0 R).toReal) •
            terminalBaseDrift κ c x0 := by
  have hD := corePosteriorDenominatorReal_eq_local_add_annulus
    hc ht hδ hmargin hR hsafe
  rw [corePosteriorNumerator_eq_local_add_remainder]
  rw [hD]
  ext <;>
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  all_goals ring

/-- Exact identification of the local centred term with the fixed-chart
rescaled centred integral. -/
theorem localCenteredDefect_eq_rescaled
    {ε : ℝ} (hε : 0 < ε) (κ c : ℝ) (x0 : ℝ × ℝ) (R : ℝ) :
    localCorePosteriorNumerator κ c (1 - ε) x0 R -
        localCorePosteriorDenominatorReal κ c ε x0 R •
          terminalBaseDrift κ c x0 =
      rescaledLocalCorePosteriorNumerator κ c ε x0 R -
        rescaledLocalCorePosteriorDenominator κ c ε x0 R •
          terminalBaseDrift κ c x0 := by
  rw [localCorePosteriorNumerator_eq_rescaled hε]
  rw [localCorePosteriorDenominatorReal_eq_rescaled hε]

end

end VPSP.RadialTwistCoreCenteredDecomposition

#print axioms VPSP.RadialTwistCoreCenteredDecomposition.localCorePosteriorDenominator_toReal_eq_real
#print axioms VPSP.RadialTwistCoreCenteredDecomposition.corePosteriorDenominatorReal_eq_local_add_annulus
#print axioms VPSP.RadialTwistCoreCenteredDecomposition.normalized_coreCenteredDefect_eq_local_add_annulus
#print axioms VPSP.RadialTwistCoreCenteredDecomposition.localCenteredDefect_eq_rescaled
