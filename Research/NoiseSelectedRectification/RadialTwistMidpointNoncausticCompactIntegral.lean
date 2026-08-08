import Research.NoiseSelectedRectification.RadialTwistMidpointNoncausticCompactGap
import Research.NoiseSelectedRectification.RadialTwistPosteriorDenominatorSpatialModulus
import Research.NoiseSelectedRectification.RadialTwistCausticLaw

/-!
# Integrated suppression of compact noncaustic midpoint regions

This file integrates the pointwise noncaustic kernel gap against the actual
standard-Gaussian source.  On every compact set avoiding the origin and all
midpoint caustic circles, the rescaled positive-refresh contribution is
bounded by its Gaussian mass times `exp (-m^2/(2 epsilon^2))`.

The theorem handles a fixed compact complement.  Passing to expanding
compacts still requires a separate Gaussian source-tail argument, and the
compact set must be chosen compatibly with the disjoint tube decomposition.
-/

namespace VPSP.RadialTwistMidpointNoncausticCompactIntegral

open Filter Topology Set MeasureTheory
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.GaussianRadialTwistProbability
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistMidpointPosteriorVelocity
open VPSP.RadialTwistMidpointNoncausticCompactGap
open VPSP.RadialTwistPosteriorDenominatorSpatialModulus
open VPSP.RadialTwistCausticLaw

noncomputable section

def compactNoncausticRescaledContribution
    (κ ε : ℝ) (K : Set (ℝ × ℝ)) : ℝ :=
  ∫ x in K, rescaledContractedMidpointKernel κ ε x
    ∂standardGaussianMeasure

theorem exp_neg_sq_div_two_mul_sq_tendsto_zero
    {m : ℝ} (hm : 0 < m) :
    Tendsto (fun ε : ℝ => Real.exp (-(m ^ 2) / (2 * ε ^ 2)))
      (𝓝[>] 0) (𝓝 0) := by
  have hinv : Tendsto (fun ε : ℝ => ε⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero
  have hsq : Tendsto (fun ε : ℝ => (ε⁻¹) ^ 2) (𝓝[>] 0) atTop :=
    (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp hinv
  have hcoef : -(m ^ 2) / 2 < 0 := by
    nlinarith [sq_pos_of_pos hm]
  have hbot : Tendsto
      (fun ε : ℝ => (-(m ^ 2) / 2) * (ε⁻¹) ^ 2)
      (𝓝[>] 0) atBot := hsq.const_mul_atTop_of_neg hcoef
  have hexp := Real.tendsto_exp_atBot.comp hbot
  apply hexp.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε0 : ε ≠ 0 := ne_of_gt (show 0 < ε from hε)
  simp only [Function.comp_apply]
  congr 1
  field_simp [hε0]

/-- Fixed-compact noncaustic source mass is exponentially negligible on the
caustic `epsilon^2` kernel scale.  The witnesses `m` and `B` are genuine:
`m` is the attained zero-noise output gap and `B` bounds the source norm. -/
theorem exists_compactNoncausticRescaledContribution_bound
    {κ : ℝ} {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hKne : K.Nonempty)
    (havoid : ∀ x ∈ K,
      x ≠ 0 ∧ radiusSquared x ∉ midpointCausticRadiusSqSet κ) :
    ∃ m > 0, ∃ B > 0, ∀ {ε : ℝ}, ε ∈ Ioc (0 : ℝ) 1 →
      ε ^ 2 * B ≤ m →
      compactNoncausticRescaledContribution κ ε K ≤
        ((2 / Real.pi) * Real.exp (-(m ^ 2) / (2 * ε ^ 2))) *
          (standardGaussianMeasure K).toReal := by
  obtain ⟨m, hm, hmK⟩ :=
    exists_pos_le_norm_midpointInterpolation_on_compact hK hKne havoid
  obtain ⟨B, hB, hBK⟩ := hK.isBounded.exists_pos_norm_le
  refine ⟨m, hm, B, hB, ?_⟩
  intro ε hε hscale
  let C := (2 / Real.pi) * Real.exp (-(m ^ 2) / (2 * ε ^ 2))
  have hc : 0 < ε ^ 2 := sq_pos_of_pos hε.1
  have hv : 0 < ouPosteriorVariance (ε ^ 2) (1 / 2 : ℝ) :=
    ouPosteriorVariance_pos hc (by norm_num)
  have hkernelIntegrable : Integrable
      (rescaledContractedMidpointKernel κ ε)
      standardGaussianMeasure := by
    unfold rescaledContractedMidpointKernel
    exact (additiveGaussianKernelReal_integrable_source
      hv κ (ε ^ 2) (1 / 2 : ℝ) 0).const_mul (ε ^ 2)
  have hconstIntegrable : IntegrableOn (fun _ : ℝ × ℝ => C) K
      standardGaussianMeasure := integrableOn_const
  have hmono : compactNoncausticRescaledContribution κ ε K ≤
      ∫ _x in K, C ∂standardGaussianMeasure := by
    apply setIntegral_mono_on hkernelIntegrable.integrableOn hconstIntegrable
      hK.isClosed.measurableSet
    intro x hx
    have hhalf := half_gap_le_norm_ouContractedInterpolation_midpoint
      hε (hBK x hx) (hmK x hx) hscale
    exact rescaledContractedMidpointKernel_le_of_half_gap
      hε.1 hm.le hhalf
  calc
    compactNoncausticRescaledContribution κ ε K ≤
        ∫ _x in K, C ∂standardGaussianMeasure := hmono
    _ = C * (standardGaussianMeasure K).toReal := by
      rw [setIntegral_const]
      simp [Measure.real, mul_comm]
    _ = ((2 / Real.pi) * Real.exp (-(m ^ 2) / (2 * ε ^ 2))) *
          (standardGaussianMeasure K).toReal := rfl

/-- Every fixed compact noncaustic source region has vanishing contribution
to the rescaled midpoint denominator.  This is an actual set-integral limit,
not merely a pointwise kernel statement. -/
theorem compactNoncausticRescaledContribution_tendsto_zero
    {κ : ℝ} {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hKne : K.Nonempty)
    (havoid : ∀ x ∈ K,
      x ≠ 0 ∧ radiusSquared x ∉ midpointCausticRadiusSqSet κ) :
    Tendsto (fun ε : ℝ => compactNoncausticRescaledContribution κ ε K)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨m, hm, B, hB, hbound⟩ :=
    exists_compactNoncausticRescaledContribution_bound hK hKne havoid
  have hscaleT : Tendsto (fun ε : ℝ => ε ^ 2 * B)
      (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun ε : ℝ => ε ^ 2 * B) 0 := by fun_prop
    simpa using hcont.tendsto.mono_left
      (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from inf_le_left)
  have hscale : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ^ 2 * B ≤ m := by
    have hevent := hscaleT.eventually (Iio_mem_nhds hm)
    exact hevent.mono fun _ h => h.le
  have hnonneg : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      0 ≤ compactNoncausticRescaledContribution κ ε K := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    unfold compactNoncausticRescaledContribution
    apply integral_nonneg_of_ae
    exact Filter.Eventually.of_forall fun x => by
      rw [rescaledContractedMidpointKernel_eq
        (ne_of_gt (show 0 < ε from hε))]
      positivity
  let g : ℝ → ℝ := fun ε =>
    ((2 / Real.pi) * Real.exp (-(m ^ 2) / (2 * ε ^ 2))) *
      (standardGaussianMeasure K).toReal
  have hg : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    have he := exp_neg_sq_div_two_mul_sq_tendsto_zero hm
    have hleft := (tendsto_const_nhds : Tendsto
      (fun _ : ℝ => 2 / Real.pi) (𝓝[>] 0) (𝓝 (2 / Real.pi))).mul he
    have hmass : Tendsto
      (fun _ : ℝ => (standardGaussianMeasure K).toReal)
        (𝓝[>] 0) (𝓝 (standardGaussianMeasure K).toReal) :=
      tendsto_const_nhds
    simpa [g] using hleft.mul hmass
  have hupper : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      compactNoncausticRescaledContribution κ ε K ≤ g ε := by
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num), hscale]
      with ε hε hs
    exact hbound hε hs
  exact squeeze_zero' hnonneg hupper hg

/-- The rescaled midpoint kernel is globally bounded by its exactly cancelled
two-dimensional height.  No injectivity or noncaustic hypothesis is used. -/
theorem rescaledContractedMidpointKernel_le_two_div_pi
    {ε : ℝ} (hε : ε ≠ 0) (κ : ℝ) (x : ℝ × ℝ) :
    rescaledContractedMidpointKernel κ ε x ≤ 2 / Real.pi := by
  rw [rescaledContractedMidpointKernel_eq hε]
  apply mul_le_of_le_one_right (by positivity)
  rw [Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (by norm_num)
    (by unfold radiusSquared; positivity)

/-- Hence every measurable source region is controlled by its true Gaussian
mass, uniformly in the positive refresh scale. -/
theorem setIntegral_rescaledContractedMidpointKernel_le
    {κ ε : ℝ} (hε : ε ≠ 0) {S : Set (ℝ × ℝ)}
    (hS : MeasurableSet S) :
    (∫ x in S, rescaledContractedMidpointKernel κ ε x
        ∂standardGaussianMeasure) ≤
      (2 / Real.pi) * (standardGaussianMeasure S).toReal := by
  have hc : 0 < ε ^ 2 := sq_pos_of_ne_zero hε
  have hv : 0 < ouPosteriorVariance (ε ^ 2) (1 / 2 : ℝ) :=
    ouPosteriorVariance_pos hc (by norm_num)
  have hkernelIntegrable : Integrable
      (rescaledContractedMidpointKernel κ ε)
      standardGaussianMeasure := by
    unfold rescaledContractedMidpointKernel
    exact (additiveGaussianKernelReal_integrable_source
      hv κ (ε ^ 2) (1 / 2 : ℝ) 0).const_mul (ε ^ 2)
  have hconstIntegrable : IntegrableOn
      (fun _ : ℝ × ℝ => 2 / Real.pi) S standardGaussianMeasure :=
    integrableOn_const
  have hmono := setIntegral_mono_on hkernelIntegrable.integrableOn
    hconstIntegrable hS
    (fun x _ => rescaledContractedMidpointKernel_le_two_div_pi hε κ x)
  calc
    (∫ x in S, rescaledContractedMidpointKernel κ ε x
        ∂standardGaussianMeasure) ≤
        ∫ _x in S, (2 / Real.pi) ∂standardGaussianMeasure := hmono
    _ = (2 / Real.pi) * (standardGaussianMeasure S).toReal := by
      rw [setIntegral_const]
      simp [Measure.real, mul_comm]

/-- The unbounded source tail has the exact Gaussian bound, uniform in
refresh.  It is the second half of the compact-complement exhaustion. -/
theorem setIntegral_rescaledContractedMidpointKernel_closedRadialTail_le
    {κ ε R : ℝ} (hε : ε ≠ 0) (hR : 0 ≤ R) :
    (∫ x in closedRadialTail R,
        rescaledContractedMidpointKernel κ ε x
        ∂standardGaussianMeasure) ≤
      (2 / Real.pi) * Real.exp (-R / 2) := by
  have hbound := setIntegral_rescaledContractedMidpointKernel_le
    (κ := κ) hε (measurableSet_closedRadialTail R)
  rw [standardGaussianMeasure_closedRadialTail R hR] at hbound
  rw [ENNReal.toReal_ofReal (Real.exp_nonneg _)] at hbound
  exact hbound

theorem radialTailEnvelope_tendsto_zero :
    Tendsto (fun R : ℝ => (2 / Real.pi) * Real.exp (-R / 2))
      atTop (𝓝 0) := by
  have hlinear : Tendsto (fun R : ℝ => -(1 / 2 : ℝ) * R)
      atTop atBot := tendsto_id.const_mul_atTop_of_neg (by norm_num)
  have hexp := Real.tendsto_exp_atBot.comp hlinear
  have hscaled := (tendsto_const_nhds : Tendsto
    (fun _ : ℝ => 2 / Real.pi) atTop (𝓝 (2 / Real.pi))).mul hexp
  convert hscaled using 1
  · funext R
    simp only [Function.comp_apply]
    congr 2
    ring_nf
  · ring_nf

/-- Uniform tightness of the rescaled likelihood family in the source
variable.  The cutoff is chosen independently of the refresh scale. -/
theorem exists_uniform_closedRadialTail_bound
    {κ η : ℝ} (hη : 0 < η) :
    ∃ R ≥ 0, ∀ {ε : ℝ}, ε ≠ 0 →
      (∫ x in closedRadialTail R,
          rescaledContractedMidpointKernel κ ε x
          ∂standardGaussianMeasure) ≤ η := by
  have hevent := radialTailEnvelope_tendsto_zero.eventually (Iio_mem_nhds hη)
  rcases (eventually_atTop.1 hevent) with ⟨R0, hR0⟩
  let R := max 0 R0
  refine ⟨R, le_max_left _ _, ?_⟩
  intro ε hε
  have htail :=
    setIntegral_rescaledContractedMidpointKernel_closedRadialTail_le
      (κ := κ) (ε := ε) (R := R) hε (le_max_left _ _)
  exact htail.trans (hR0 R (le_max_right _ _)).le

end

end VPSP.RadialTwistMidpointNoncausticCompactIntegral

#print axioms VPSP.RadialTwistMidpointNoncausticCompactIntegral.exists_compactNoncausticRescaledContribution_bound
#print axioms VPSP.RadialTwistMidpointNoncausticCompactIntegral.exp_neg_sq_div_two_mul_sq_tendsto_zero
#print axioms VPSP.RadialTwistMidpointNoncausticCompactIntegral.compactNoncausticRescaledContribution_tendsto_zero
#print axioms VPSP.RadialTwistMidpointNoncausticCompactIntegral.setIntegral_rescaledContractedMidpointKernel_closedRadialTail_le
#print axioms VPSP.RadialTwistMidpointNoncausticCompactIntegral.exists_uniform_closedRadialTail_bound
