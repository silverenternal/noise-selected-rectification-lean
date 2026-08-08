import Research.NoiseSelectedRectification.RadialTwistCoreAnnulusSchedule

/-!
# Terminal core-annulus denominator remainder

This file is the denominator-side companion to the core-annulus numerator
estimate.  It keeps the actual additive Gaussian kernel and the actual
standard-Gaussian source measure, but has no response/velocity factor.

An independent fixed box of radius `r0` supplies the lower bound for the
actual core denominator.  The outer cutoff follows
`R(epsilon) = epsilon^(-1/2)`.  These two radii must remain distinct: using
the growing outer radius in the denominator lower bound would destroy the
normalization argument.
-/

namespace VPSP.RadialTwistCoreAnnulusDenominator

open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.GaussianRadialTwistProbability
open VPSP.RadialTwistCoreInjectivity
open VPSP.RadialTwistCorePosteriorGate
open VPSP.RadialTwistCoreInteriorMargin
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistOUContractedInjectivity
open VPSP.TranslatedDilatedGaussianMass
open VPSP.RadialTwistPositiveNoisePosterior
open VPSP.RadialTwistLocalCorePosterior
open VPSP.RadialTwistLocalCoreNumerator
open VPSP.PlanarMehlerKernel
open VPSP.GaussianFirstMomentAnnulus
open VPSP.RadialTwistCoreAnnulusNumerator
open VPSP.RadialTwistCoreAnnulusSchedule
open VPSP.TerminalTwoScaleSchedule
open VPSP.VariableGaussianAnnulusSchedule

noncomputable section

local instance : Measure.IsAddHaarMeasure volume (G := ℝ × ℝ) :=
  Measure.prod.instIsAddHaarMeasure _ _

/-- Actual denominator mass coming from the local terminal source box. -/
def localCorePosteriorDenominator
    (κ c t : ℝ) (x0 : ℝ × ℝ) (R : ℝ) : ENNReal :=
  ∫⁻ y in localBox x0 (1 - t) R,
    posteriorAdditiveKernel c t (ouContractedInterpolation κ c t y)
      (ouContractedInterpolation κ c t x0) ∂standardGaussianMeasure

/-- Actual denominator mass from core sources outside the local box. -/
def coreAnnulusDenominatorRemainder
    (κ α c t : ℝ) (x0 : ℝ × ℝ) (R : ℝ) : ENNReal :=
  ∫⁻ y in coreAnnulus κ α t x0 R,
    posteriorAdditiveKernel c t (ouContractedInterpolation κ c t y)
      (ouContractedInterpolation κ c t x0) ∂standardGaussianMeasure

/-- Pull the mapped core denominator back to the true Gaussian source. -/
theorem corePosteriorDenominator_eq_source_lintegral
    (κ α c t : ℝ) (x0 : ℝ × ℝ) :
    corePosteriorDenominator κ α c t
        (ouContractedInterpolation κ c t x0) =
      ∫⁻ y in radialCore κ α,
        posteriorAdditiveKernel c t (ouContractedInterpolation κ c t y)
          (ouContractedInterpolation κ c t x0) ∂standardGaussianMeasure := by
  have hk : Measurable (fun m : ℝ × ℝ =>
      posteriorAdditiveKernel c t m
        (ouContractedInterpolation κ c t x0)) := by
    unfold posteriorAdditiveKernel additiveGaussianKernel
      additiveGaussianKernelReal ouPosteriorVariance radiusSquared
    fun_prop
  unfold corePosteriorDenominator contractedCoreMeasure
  rw [lintegral_map hk (measurable_ouContractedInterpolation κ c t)]

/-- Exact local-plus-annulus decomposition.  The strict-interior hypotheses
are used only to certify that the local box is genuinely inside the core. -/
theorem corePosteriorDenominator_eq_local_add_annulus
    {κ α c t δ R : ℝ} {x0 : ℝ × ℝ}
    (ht : t < 1) (hδ : 0 < δ)
    (hmargin : radiusSquared x0 ≤ coreThreshold κ α - δ)
    (hR : 0 ≤ R)
    (hsafe : (1 - t) * R ≤ safeScaledRadius x0 δ) :
    corePosteriorDenominator κ α c t
        (ouContractedInterpolation κ c t x0) =
      localCorePosteriorDenominator κ c t x0 R +
        coreAnnulusDenominatorRemainder κ α c t x0 R := by
  let f : ℝ × ℝ → ENNReal := fun y =>
    posteriorAdditiveKernel c t (ouContractedInterpolation κ c t y)
      (ouContractedInterpolation κ c t x0)
  have hsub : localBox x0 (1 - t) R ⊆ radialCore κ α :=
    localBox_subset_radialCore_of_interior_margin
      hδ hmargin ht hR hsafe
  have hsplit := lintegral_inter_add_sdiff
    (μ := standardGaussianMeasure) f (radialCore κ α)
      (measurableSet_localBox x0 (1 - t) R)
  have hinter : radialCore κ α ∩ localBox x0 (1 - t) R =
      localBox x0 (1 - t) R := inter_eq_right.mpr hsub
  rw [hinter] at hsplit
  rw [corePosteriorDenominator_eq_source_lintegral]
  exact hsplit.symm

/-- On the core, the true ENNReal posterior kernel is dominated by the
zero-moment Gaussian weight in the rescaled source coordinate. -/
theorem posteriorAdditiveKernel_le_coreAnnulusWeight
    {κ α c t : ℝ} (hκ : κ ≠ 0) (hκsmall : 4 * |κ| ≤ α)
    (hc : 0 < c) (hc1 : c ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hlower : 0 < coreContractedLowerFactor α c t)
    {x0 y : ℝ × ℝ}
    (hx0 : x0 ∈ radialCore κ α) (hy : y ∈ radialCore κ α) :
    posteriorAdditiveKernel c t (ouContractedInterpolation κ c t y)
        (ouContractedInterpolation κ c t x0) ≤
      ENNReal.ofReal
        (localPosteriorKernelPeak c t *
          planarGaussianFirstMomentWeight
            (coreAnnulusExponent α c t) 0 1
            ((1 - t)⁻¹ • (y - x0))) := by
  let epsilon := 1 - t
  let xi : ℝ × ℝ := epsilon⁻¹ • (y - x0)
  let L := coreContractedLowerFactor α c t
  have hsep := contracted_radiusSquared_lower_rescaled hκ hκsmall hc.le hc1
    ht0 ht1 hlower hx0 hy
  change epsilon ^ 2 * L ^ 2 * radiusSquared xi ≤
    2 * radiusSquared
      (ouContractedInterpolation κ c t y -
        ouContractedInterpolation κ c t x0) at hsep
  have hexponent :
      -radiusSquared
          (ouContractedInterpolation κ c t x0 -
            ouContractedInterpolation κ c t y) /
          (2 * ouPosteriorVariance c t) ≤
        -(coreAnnulusExponent α c t * radiusSquared xi) := by
    have hrev : radiusSquared
        (ouContractedInterpolation κ c t x0 -
          ouContractedInterpolation κ c t y) =
        radiusSquared
          (ouContractedInterpolation κ c t y -
            ouContractedInterpolation κ c t x0) := by
      unfold radiusSquared
      simp only [Prod.fst_sub, Prod.snd_sub]
      ring
    rw [hrev]
    unfold coreAnnulusExponent ouPosteriorVariance
    change -radiusSquared _ / (2 * (epsilon ^ 2 * c)) ≤
      -(L ^ 2 / (4 * c) * radiusSquared xi)
    have hden : 0 < 4 * c * epsilon ^ 2 := by
      dsimp [epsilon]
      positivity
    have hepsilon0 : epsilon ≠ 0 := by
      dsimp [epsilon]
      exact ne_of_gt (sub_pos.mpr ht1)
    rw [neg_div, neg_le_neg_iff]
    calc
      L ^ 2 / (4 * c) * radiusSquared xi =
          (epsilon ^ 2 * L ^ 2 * radiusSquared xi) /
            (4 * c * epsilon ^ 2) := by
        field_simp [ne_of_gt hc, hepsilon0]
      _ ≤ (2 * radiusSquared
          (ouContractedInterpolation κ c t y -
            ouContractedInterpolation κ c t x0)) /
              (4 * c * epsilon ^ 2) :=
        div_le_div_of_nonneg_right hsep hden.le
      _ = radiusSquared
          (ouContractedInterpolation κ c t y -
            ouContractedInterpolation κ c t x0) /
              (2 * (epsilon ^ 2 * c)) := by
        field_simp [ne_of_gt hc, hepsilon0]
        ring
  apply ENNReal.ofReal_le_ofReal
  unfold additiveGaussianKernelReal localPosteriorKernelPeak
  simp only [planarGaussianFirstMomentWeight, zero_mul, zero_add]
  have hexp' :
      Real.exp
          (-radiusSquared
            (ouContractedInterpolation κ c t x0 -
              ouContractedInterpolation κ c t y) /
            (2 * ouPosteriorVariance c t)) ≤
        Real.exp
          (-coreAnnulusExponent α c t *
            radiusSquared ((1 - t)⁻¹ • (y - x0))) * 1 := by
    simpa [xi, neg_mul] using (Real.exp_le_exp.mpr hexponent)
  exact mul_le_mul_of_nonneg_left hexp'
    (inv_nonneg.mpr (mul_nonneg
      (mul_nonneg (by norm_num) Real.pi_pos.le)
      (ouPosteriorVariance_pos hc ht1).le))

private theorem normalizedCoreAnnulusZeroMoment_integrable
    {α c t : ℝ} (hc : 0 < c) (ht : t < 1)
    (hlower : 0 < coreContractedLowerFactor α c t)
    (x0 : ℝ × ℝ) :
    Integrable (fun y : ℝ × ℝ =>
      planarGaussianFirstMomentWeight (coreAnnulusExponent α c t) 0 1
        ((1 - t)⁻¹ • (y - x0))) volume := by
  have ha : 0 < coreAnnulusExponent α c t := by
    unfold coreAnnulusExponent
    positivity
  have hbase := planarGaussianFirstMomentWeight_integrable ha
    (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 1)
  have hscale : (1 - t)⁻¹ ≠ 0 :=
    inv_ne_zero (ne_of_gt (sub_pos.mpr ht))
  simpa using (hbase.comp_smul hscale).comp_sub_right x0

/-- Quantitative true-Gaussian annulus bound.  Kernel height and the planar
Jacobian cancel exactly, leaving a nonsingular Gaussian zero-moment tail. -/
theorem coreAnnulusDenominatorRemainder_toReal_le_tail
    {κ α c t δ R : ℝ} {x0 : ℝ × ℝ}
    (hκ : κ ≠ 0) (hκsmall : 4 * |κ| ≤ α)
    (hc : 0 < c) (hc1 : c ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hlower : 0 < coreContractedLowerFactor α c t)
    (hδ : 0 < δ)
    (hmargin : radiusSquared x0 ≤ coreThreshold κ α - δ)
    (_hR : 0 ≤ R)
    (_hsafe : (1 - t) * R ≤ safeScaledRadius x0 δ) :
    (coreAnnulusDenominatorRemainder κ α c t x0 R).toReal ≤
      (2 * Real.pi)⁻¹ * (2 * Real.pi * c)⁻¹ *
        planarGaussianFirstMomentTail
          (coreAnnulusExponent α c t) 0 1 R := by
  let W : ℝ × ℝ → ℝ := fun y =>
    planarGaussianFirstMomentWeight (coreAnnulusExponent α c t) 0 1
      ((1 - t)⁻¹ • (y - x0))
  let P : ℝ := localPosteriorKernelPeak c t
  let K : ℝ := (2 * Real.pi)⁻¹
  let U : ℝ := K * (2 * Real.pi * c)⁻¹ *
    planarGaussianFirstMomentTail (coreAnnulusExponent α c t) 0 1 R
  have hx0 : x0 ∈ radialCore κ α := by
    change radiusSquared x0 ≤ coreThreshold κ α
    linarith
  have hWint : Integrable W volume :=
    normalizedCoreAnnulusZeroMoment_integrable hc ht1 hlower x0
  have hW0 : ∀ y, 0 ≤ W y := fun y =>
    planarGaussianFirstMomentWeight_nonneg (by norm_num) (by norm_num) _
  have hP0 : 0 ≤ P := localPosteriorKernelPeak_nonneg hc ht1
  have hmajorize : coreAnnulusDenominatorRemainder κ α c t x0 R ≤
      ∫⁻ y in coreAnnulus κ α t x0 R,
        ENNReal.ofReal (P * W y) ∂standardGaussianMeasure := by
    unfold coreAnnulusDenominatorRemainder
    exact setLIntegral_mono' (measurableSet_coreAnnulus κ α t x0 R)
      fun y hy => by
        simpa [P, W] using posteriorAdditiveKernel_le_coreAnnulusWeight
          hκ hκsmall hc hc1 ht0 ht1 hlower hx0 hy.1
  have hwithDensity :
      (∫⁻ y in coreAnnulus κ α t x0 R,
        ENNReal.ofReal (P * W y) ∂standardGaussianMeasure) =
      ∫⁻ y in coreAnnulus κ α t x0 R,
        standardGaussianDensity y * ENNReal.ofReal (P * W y) ∂volume := by
    rw [standardGaussianMeasure]
    have hWmeas : Measurable W := by
      unfold W planarGaussianFirstMomentWeight coreAnnulusExponent
        radiusSquared
      fun_prop
    exact setLIntegral_withDensity_eq_setLIntegral_mul volume
      standardGaussianDensity_measurable
      (hWmeas.const_mul P).ennreal_ofReal
      (measurableSet_coreAnnulus κ α t x0 R)
  have hdensity : ∀ y : ℝ × ℝ,
      standardGaussianDensity y ≤ ENNReal.ofReal K := by
    intro y
    simpa [K, gaussianDensityUpperBound] using standardGaussianDensity_le_upper y
  have henlarge :
      (∫⁻ y in coreAnnulus κ α t x0 R,
        standardGaussianDensity y * ENNReal.ofReal (P * W y) ∂volume) ≤
      ∫⁻ y in (localBox x0 (1 - t) R)ᶜ,
        ENNReal.ofReal (K * (P * W y)) ∂volume := by
    rw [← lintegral_indicator (measurableSet_coreAnnulus κ α t x0 R),
      ← lintegral_indicator (measurableSet_localBox x0 (1 - t) R).compl]
    apply lintegral_mono
    intro y
    by_cases hy : y ∈ coreAnnulus κ α t x0 R
    · have hyc : y ∈ (localBox x0 (1 - t) R)ᶜ := hy.2
      simp only [hy, hyc, indicator_of_mem]
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ K)]
      exact mul_le_mul_left (hdensity y) _
    · simp [hy]
  have hrealIntegral :
      (∫ y in (localBox x0 (1 - t) R)ᶜ,
          K * (P * W y) ∂volume) = U := by
    have hscale := integral_normalized_weight_compl_localBox_eq
      (sub_pos.mpr ht1) x0 (coreAnnulusExponent α c t) 0 1 R
    calc
      (∫ y in (localBox x0 (1 - t) R)ᶜ,
          K * (P * W y) ∂volume) =
        K * P * (∫ y in (localBox x0 (1 - t) R)ᶜ, W y ∂volume) := by
          rw [← integral_const_mul]
          apply setIntegral_congr_fun
            (measurableSet_localBox x0 (1 - t) R).compl
          intro y _
          ring
      _ = K * P * ((1 - t) ^ 2 *
          planarGaussianFirstMomentTail
            (coreAnnulusExponent α c t) 0 1 R) := by rw [hscale]
      _ = U := by
        unfold P U K localPosteriorKernelPeak ouPosteriorVariance
        field_simp [ne_of_gt hc, ne_of_gt (sub_pos.mpr ht1), Real.pi_ne_zero]
  have hrealInt : Integrable (fun y => K * (P * W y)) volume :=
    (hWint.const_mul P).const_mul K
  have hlintegral :
      (∫⁻ y in (localBox x0 (1 - t) R)ᶜ,
          ENNReal.ofReal (K * (P * W y)) ∂volume) = ENNReal.ofReal U := by
    rw [← ofReal_integral_eq_lintegral_ofReal hrealInt.integrableOn]
    · rw [hrealIntegral]
    · exact ae_restrict_of_forall_mem
        (measurableSet_localBox x0 (1 - t) R).compl fun y _ =>
          mul_nonneg (by unfold K; positivity) (mul_nonneg hP0 (hW0 y))
  have hremENN : coreAnnulusDenominatorRemainder κ α c t x0 R ≤
      ENNReal.ofReal U := hmajorize.trans (hwithDensity.le.trans (henlarge.trans_eq hlintegral))
  have hremTop : coreAnnulusDenominatorRemainder κ α c t x0 R ≠ ∞ :=
    (hremENN.trans_lt ENNReal.ofReal_ne_top.lt_top).ne
  have hU0 : 0 ≤ U := by
    have htail0 : 0 ≤ planarGaussianFirstMomentTail
        (coreAnnulusExponent α c t) 0 1 R := by
      apply integral_nonneg_of_ae
      exact ae_restrict_of_forall_mem (measurableSet_xiBox R).compl
        fun y _ => planarGaussianFirstMomentWeight_nonneg
          (by norm_num) (by norm_num) y
    unfold U K
    exact mul_nonneg
      (mul_nonneg (by positivity) (by positivity)) htail0
  have htoReal := (ENNReal.toReal_le_toReal hremTop ENNReal.ofReal_ne_top).2 hremENN
  change (coreAnnulusDenominatorRemainder κ α c t x0 R).toReal ≤ U
  rw [ENNReal.toReal_ofReal hU0] at htoReal
  exact htoReal

/-- Relative quantitative estimate using the independent fixed-radius lower
bound for the actual core posterior denominator. -/
theorem normalized_coreAnnulusDenominatorRemainder_le_tail
    {κ α c t δ r0 R B0 : ℝ} {x0 : ℝ × ℝ}
    (hκ : κ ≠ 0) (hκsmall : 4 * |κ| ≤ α)
    (hc : 0 < c) (hc1 : c ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hlower : 0 < coreContractedLowerFactor α c t)
    (hδ : 0 < δ)
    (hmargin : radiusSquared x0 ≤ coreThreshold κ α - δ)
    (hr0 : 0 < r0)
    (hsafe0 : (1 - t) * r0 ≤ safeScaledRadius x0 δ)
    (hR : 0 ≤ R)
    (hsafeR : (1 - t) * R ≤ safeScaledRadius x0 δ)
    (hx0B : radiusSquared x0 ≤ B0) :
    (corePosteriorDenominator κ α c t
        (ouContractedInterpolation κ c t x0)).toReal⁻¹ *
      (coreAnnulusDenominatorRemainder κ α c t x0 R).toReal ≤
    ((localMassLowerConstant B0 r0 *
        localKernelMassScale α c t r0).toReal)⁻¹ *
      ((2 * Real.pi)⁻¹ * (2 * Real.pi * c)⁻¹ *
        planarGaussianFirstMomentTail
          (coreAnnulusExponent α c t) 0 1 R) := by
  let L : ENNReal := localMassLowerConstant B0 r0 *
    localKernelMassScale α c t r0
  let D : ENNReal := corePosteriorDenominator κ α c t
    (ouContractedInterpolation κ c t x0)
  let E : ENNReal := coreAnnulusDenominatorRemainder κ α c t x0 R
  let U : ℝ := (2 * Real.pi)⁻¹ * (2 * Real.pi * c)⁻¹ *
    planarGaussianFirstMomentTail (coreAnnulusExponent α c t) 0 1 R
  have hLleD : L ≤ D :=
    local_core_denominator_scale_cancelled_lower hκ hκsmall hc hc1 ht0 ht1
      hδ hmargin hr0.le hsafe0 hx0B
  have hLtop : L ≠ ∞ := by
    unfold L localMassLowerConstant unitScaleGaussianDensityLower
      localKernelMassScale
    repeat' apply ENNReal.mul_ne_top
    all_goals exact ENNReal.ofReal_ne_top
  have hDtop : D ≠ ∞ :=
    (corePosteriorDenominator_lt_top hc ht1
      (ouContractedInterpolation κ c t x0)).ne
  have hLposENN : 0 < L := by
    unfold L
    exact ENNReal.mul_pos
      (ne_of_gt (localMassLowerConstant_pos hr0))
      (ne_of_gt (localKernelMassScale_pos hc))
  have hLpos : 0 < L.toReal := ENNReal.toReal_pos hLposENN.ne' hLtop
  have hDreal : L.toReal ≤ D.toReal :=
    (ENNReal.toReal_le_toReal hLtop hDtop).2 hLleD
  have hDpos : 0 < D.toReal := hLpos.trans_le hDreal
  have hE : E.toReal ≤ U :=
    coreAnnulusDenominatorRemainder_toReal_le_tail
      hκ hκsmall hc hc1 ht0 ht1 hlower hδ hmargin hR hsafeR
  have hU0 : 0 ≤ U := (ENNReal.toReal_nonneg.trans hE)
  change D.toReal⁻¹ * E.toReal ≤ L.toReal⁻¹ * U
  calc
    D.toReal⁻¹ * E.toReal ≤ D.toReal⁻¹ * U :=
      mul_le_mul_of_nonneg_left hE (inv_pos.mpr hDpos).le
    _ ≤ L.toReal⁻¹ * U :=
      mul_le_mul_of_nonneg_right
        ((inv_le_inv₀ hDpos hLpos).2 hDreal) hU0

/-- The varying-exponent zero-moment Gaussian tail vanishes on the certified
two-scale schedule. -/
theorem coreAnnulusZeroMomentTail_twoScale_tendsto_zero
    {α c : ℝ} (hc : 0 < c) (hα : 18 * α < 1) :
    Tendsto
      (fun epsilon : ℝ =>
        planarGaussianFirstMomentTail
          (coreAnnulusExponent α c (1 - epsilon)) 0 1
          (terminalTwoScaleRadius epsilon))
      (nhdsWithin (0 : ℝ) (Ioi 0)) (𝓝 0) := by
  let a0 := terminalCoreAnnulusExponentLower α c
  have ha0 : 0 < a0 := terminalCoreAnnulusExponentLower_pos hc hα
  have hhalf : ∀ᶠ epsilon in nhdsWithin (0 : ℝ) (Ioi 0),
      epsilon ≤ 1 / 2 :=
    (eventually_le_nhds (show (0 : ℝ) < 1 / 2 by norm_num)).filter_mono
      inf_le_left
  apply variableExponentTail_twoScale_tendsto_zero ha0
    (by norm_num) (by norm_num)
  filter_upwards [self_mem_nhdsWithin, hhalf] with epsilon hepsilon hεhalf
  exact terminalCoreAnnulusExponentLower_le hc hα hepsilon.le hεhalf

/-- The actual core-annulus denominator remainder, divided by the actual
core posterior denominator, vanishes along `R(epsilon)=epsilon^(-1/2)`. -/
theorem normalized_coreAnnulusDenominatorRemainder_twoScale_tendsto_zero
    {κ α c δ r0 B0 : ℝ} {x0 : ℝ × ℝ}
    (hκ : κ ≠ 0) (hκsmall : 4 * |κ| ≤ α)
    (hc : 0 < c) (hc1 : c ≤ 1) (hα : 18 * α < 1)
    (hδ : 0 < δ)
    (hmargin : radiusSquared x0 ≤ coreThreshold κ α - δ)
    (hr0 : 0 < r0) (hx0B : radiusSquared x0 ≤ B0) :
    Tendsto
      (fun epsilon : ℝ =>
        (corePosteriorDenominator κ α c (1 - epsilon)
          (ouContractedInterpolation κ c (1 - epsilon) x0)).toReal⁻¹ *
        (coreAnnulusDenominatorRemainder κ α c (1 - epsilon) x0
          (terminalTwoScaleRadius epsilon)).toReal)
      (nhdsWithin (0 : ℝ) (Ioi 0)) (𝓝 0) := by
  let K : ℝ := (2 * Real.pi)⁻¹ * (2 * Real.pi * c)⁻¹
  let tail : ℝ → ℝ := fun epsilon =>
    planarGaussianFirstMomentTail
      (coreAnnulusExponent α c (1 - epsilon)) 0 1
      (terminalTwoScaleRadius epsilon)
  let dinv : ℝ → ℝ := fun epsilon =>
    ((localMassLowerConstant B0 r0 *
      localKernelMassScale α c (1 - epsilon) r0).toReal)⁻¹
  have htail : Tendsto tail (nhdsWithin (0 : ℝ) (Ioi 0)) (𝓝 0) :=
    coreAnnulusZeroMomentTail_twoScale_tendsto_zero hc hα
  have hdinv : Tendsto dinv
      (nhdsWithin (0 : ℝ) (Ioi 0))
      (𝓝 (((localMassLowerConstant B0 r0).toReal *
        terminalLocalKernelMassScaleReal α c r0)⁻¹)) := by
    exact denominatorLowerInverse_twoScale_tendsto
      (α := α) (B0 := B0) hc hr0
  have hbound : Tendsto (fun epsilon => dinv epsilon * (K * tail epsilon))
      (nhdsWithin (0 : ℝ) (Ioi 0)) (𝓝 0) := by
    simpa using hdinv.mul (tendsto_const_nhds.mul htail)
  have hsafeR := eventually_terminalTwoScaleRadius_safe (x0 := x0) hδ
  have hsafe0 := eventually_fixedRadius_safe (x0 := x0) (r0 := r0) hδ
  have hhalf : ∀ᶠ epsilon in nhdsWithin (0 : ℝ) (Ioi 0),
      epsilon ≤ 1 / 2 :=
    (eventually_le_nhds (show (0 : ℝ) < 1 / 2 by norm_num)).filter_mono
      inf_le_left
  apply squeeze_zero'
  · filter_upwards with epsilon
    exact mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
  · filter_upwards [self_mem_nhdsWithin, hhalf, hsafeR, hsafe0]
      with epsilon hepsilon hεhalf hsR hs0
    have ht0 : 0 ≤ 1 - epsilon := by linarith
    have ht1 : 1 - epsilon < 1 := sub_lt_self 1 hepsilon
    have hR0 : 0 ≤ terminalTwoScaleRadius epsilon :=
      (terminalTwoScaleRadius_pos hepsilon).le
    have hs : 0 ≤ ouRetainedScale c := by
      unfold ouRetainedScale
      positivity
    have hlower : 0 < coreContractedLowerFactor α c (1 - epsilon) := by
      unfold coreContractedLowerFactor
      nlinarith
    simpa [dinv, K, tail] using
      normalized_coreAnnulusDenominatorRemainder_le_tail
        hκ hκsmall hc hc1 ht0 ht1 hlower hδ hmargin hr0 hs0 hR0 hsR hx0B
  · simpa [dinv, K, tail, ENNReal.toReal_mul,
      VPSP.RadialTwistCoreAnnulusSchedule.localKernelMassScale_toReal hc]
      using hbound

end

end VPSP.RadialTwistCoreAnnulusDenominator

#print axioms VPSP.RadialTwistCoreAnnulusDenominator.corePosteriorDenominator_eq_local_add_annulus
#print axioms VPSP.RadialTwistCoreAnnulusDenominator.coreAnnulusDenominatorRemainder_toReal_le_tail
#print axioms VPSP.RadialTwistCoreAnnulusDenominator.normalized_coreAnnulusDenominatorRemainder_twoScale_tendsto_zero
