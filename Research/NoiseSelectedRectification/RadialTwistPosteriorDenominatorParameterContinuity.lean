import Research.NoiseSelectedRectification.RadialTwistPosteriorDenominatorCompactCylinder
import Research.NoiseSelectedRectification.CompactPositiveQuotientGate

/-!
# Joint parameter continuity and the compact denominator floor

This module treats `(c,t,z)` as one parameter.  At each physical point
`c > 0`, `t < 1`, half of the pointwise posterior variance supplies a local
positive variance floor.  The resulting constant Gaussian prefactor is an
integrable majorant under the true source Gaussian.  Parameter continuity of
the source integrand and dominated convergence then yield joint continuity
of the actual real posterior denominator.

Only after that analytic step is complete do we use compactness and pointwise
positivity to obtain a uniform positive floor on a compact cylinder.
-/

namespace VPSP.RadialTwistPosteriorDenominatorParameterContinuity

open Set Metric MeasureTheory
open scoped ENNReal NNReal
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.GaussianRadialTwistFlow
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistPositiveNoisePosterior
open VPSP.RadialTwistPositiveNoiseVelocity
open VPSP.RadialTwistPositiveNoiseNumerator
open VPSP.RadialTwistPosteriorDenominatorSpatialModulus
open VPSP.CompactPositiveQuotientGate

noncomputable section

/-- Parameter order is `noise × (time × observation)`. -/
abbrev PosteriorParameter := ℝ × (ℝ × (ℝ × ℝ))

def denominatorSourceIntegrand (κ : ℝ)
    (p : PosteriorParameter) (x : ℝ × ℝ) : ℝ :=
  additiveGaussianKernelReal (ouPosteriorVariance p.1 p.2.1)
    (ouContractedInterpolation κ p.1 p.2.1 x) p.2.2

def parameterizedPosteriorDenominator (κ : ℝ)
    (p : PosteriorParameter) : ℝ :=
  posteriorDenominatorReal κ p.1 p.2.1 p.2.2

/-- For every fixed source point, the likelihood integrand is jointly
continuous at every physical parameter point.  The inverse factors are
handled explicitly using positivity of the pointwise variance. -/
theorem denominatorSourceIntegrand_continuousAt
    {κ : ℝ} {p : PosteriorParameter}
    (hc : 0 < p.1) (ht : p.2.1 < 1) (x : ℝ × ℝ) :
    ContinuousAt (fun q => denominatorSourceIntegrand κ q x) p := by
  have hvpos : 0 < ouPosteriorVariance p.1 p.2.1 :=
    ouPosteriorVariance_pos hc ht
  have hvcont : ContinuousAt
      (fun q : PosteriorParameter => ouPosteriorVariance q.1 q.2.1) p := by
    unfold ouPosteriorVariance
    fun_prop
  have hcenter : ContinuousAt
      (fun q : PosteriorParameter =>
        ouContractedInterpolation κ q.1 q.2.1 x) p := by
    unfold ouContractedInterpolation ouRetainedScale
    fun_prop
  have hdiff : ContinuousAt
      (fun q : PosteriorParameter =>
        q.2.2 - ouContractedInterpolation κ q.1 q.2.1 x) p :=
    continuousAt_snd.snd.sub hcenter
  have hrad : ContinuousAt
      (fun q : PosteriorParameter =>
        radiusSquared
          (q.2.2 - ouContractedInterpolation κ q.1 q.2.1 x)) p := by
    unfold radiusSquared
    exact (hdiff.fst.pow 2).add (hdiff.snd.pow 2)
  have hdenom : ContinuousAt
      (fun q : PosteriorParameter =>
        2 * ouPosteriorVariance q.1 q.2.1) p :=
    continuousAt_const.mul hvcont
  have hdenom_ne : 2 * ouPosteriorVariance p.1 p.2.1 ≠ 0 :=
    mul_ne_zero (by norm_num) hvpos.ne'
  have hexponent : ContinuousAt
      (fun q : PosteriorParameter =>
        -radiusSquared
            (q.2.2 - ouContractedInterpolation κ q.1 q.2.1 x) /
          (2 * ouPosteriorVariance q.1 q.2.1)) p :=
    hrad.neg.div hdenom hdenom_ne
  have hprefden : ContinuousAt
      (fun q : PosteriorParameter =>
        2 * Real.pi * ouPosteriorVariance q.1 q.2.1) p :=
    (continuousAt_const.mul continuousAt_const).mul hvcont
  have hpref_ne : 2 * Real.pi * ouPosteriorVariance p.1 p.2.1 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hvpos.ne'
  have hexp : ContinuousAt (fun q : PosteriorParameter =>
      Real.exp
        (-radiusSquared
            (q.2.2 - ouContractedInterpolation κ q.1 q.2.1 x) /
          (2 * ouPosteriorVariance q.1 q.2.1))) p := by
    change ContinuousAt (Real.exp ∘ fun q : PosteriorParameter =>
      -radiusSquared
          (q.2.2 - ouContractedInterpolation κ q.1 q.2.1 x) /
        (2 * ouPosteriorVariance q.1 q.2.1)) p
    exact Real.continuous_exp.continuousAt.comp hexponent
  unfold denominatorSourceIntegrand additiveGaussianKernelReal
  exact (hprefden.inv₀ hpref_ne).mul hexp

/-- For a fixed parameter, the source integrand is strongly measurable.  No
physical positivity is needed for this measurability atom. -/
theorem denominatorSourceIntegrand_aestronglyMeasurable
    (κ : ℝ) (p : PosteriorParameter) :
    AEStronglyMeasurable (denominatorSourceIntegrand κ p)
      standardGaussianMeasure := by
  have hkernel : Continuous (fun m : ℝ × ℝ =>
      additiveGaussianKernelReal (ouPosteriorVariance p.1 p.2.1)
        m p.2.2) := by
    unfold additiveGaussianKernelReal radiusSquared
    fun_prop
  have hsource := hkernel.comp
    (continuous_ouContractedInterpolation κ p.1 p.2.1)
  exact hsource.aestronglyMeasurable

/-- Joint continuity of the genuine source integral on the physical open
parameter region.  The majorant is the constant prefactor corresponding to
half of the variance at the base point. -/
theorem sourceIntegral_continuousAt
    {κ : ℝ} {p : PosteriorParameter}
    (hc : 0 < p.1) (ht : p.2.1 < 1) :
    ContinuousAt
      (fun q => ∫ x, denominatorSourceIntegrand κ q x
        ∂standardGaussianMeasure) p := by
  let v := ouPosteriorVariance p.1 p.2.1
  let vhalf := v / 2
  let bound : ℝ × ℝ → ℝ := fun _ => (2 * Real.pi * vhalf)⁻¹
  have hv : 0 < v := ouPosteriorVariance_pos hc ht
  have hvhalf : 0 < vhalf := div_pos hv (by norm_num)
  have hvcont : ContinuousAt
      (fun q : PosteriorParameter => ouPosteriorVariance q.1 q.2.1) p := by
    unfold ouPosteriorVariance
    fun_prop
  have heventVariance : Filter.Eventually
      (fun q : PosteriorParameter =>
        vhalf < ouPosteriorVariance q.1 q.2.1) (nhds p) := by
    exact hvcont.eventually (eventually_gt_nhds (by dsimp [vhalf, v]; linarith))
  apply continuousAt_of_dominated (bound := bound)
  · exact Filter.Eventually.of_forall fun q =>
      denominatorSourceIntegrand_aestronglyMeasurable κ q
  · filter_upwards [heventVariance] with q hq
    exact Filter.Eventually.of_forall fun x => by
      have hqpos : 0 < ouPosteriorVariance q.1 q.2.1 := hvhalf.trans hq
      have hkernel0 := additiveGaussianKernelReal_nonneg hqpos
        (ouContractedInterpolation κ q.1 q.2.1 x) q.2.2
      have hkernelUpper := additiveGaussianKernelReal_le_prefactor hqpos
        (ouContractedInterpolation κ q.1 q.2.1 x) q.2.2
      have hprefOrder :
          (2 * Real.pi * ouPosteriorVariance q.1 q.2.1)⁻¹ ≤
            (2 * Real.pi * vhalf)⁻¹ := by
        rw [inv_le_inv₀
          (mul_pos (mul_pos (by norm_num) Real.pi_pos) hqpos)
          (mul_pos (mul_pos (by norm_num) Real.pi_pos) hvhalf)]
        exact mul_le_mul_of_nonneg_left hq.le
          (mul_nonneg (by norm_num) Real.pi_pos.le)
      unfold denominatorSourceIntegrand bound
      rw [Real.norm_eq_abs, abs_of_nonneg hkernel0]
      exact hkernelUpper.trans hprefOrder
  · exact integrable_const _
  · exact Filter.Eventually.of_forall fun x =>
      denominatorSourceIntegrand_continuousAt hc ht x

/-- The actual `ENNReal.toReal` posterior denominator is jointly continuous
at every physical parameter point.  Equality with the source integral is
used on an explicit neighborhood where `c > 0` and `t < 1`. -/
theorem parameterizedPosteriorDenominator_continuousAt
    {κ : ℝ} {p : PosteriorParameter}
    (hc : 0 < p.1) (ht : p.2.1 < 1) :
    ContinuousAt (parameterizedPosteriorDenominator κ) p := by
  have hsource := sourceIntegral_continuousAt (κ := κ) hc ht
  have hccont : ContinuousAt (fun q : PosteriorParameter => q.1) p :=
    continuousAt_fst
  have htcont : ContinuousAt (fun q : PosteriorParameter => q.2.1) p :=
    continuousAt_snd.fst
  have heventC : Filter.Eventually
      (fun q : PosteriorParameter => 0 < q.1) (nhds p) :=
    hccont.eventually (eventually_gt_nhds hc)
  have heventT : Filter.Eventually
      (fun q : PosteriorParameter => q.2.1 < 1) (nhds p) :=
    htcont.eventually (eventually_lt_nhds ht)
  apply hsource.congr_of_eventuallyEq
  filter_upwards [heventC, heventT] with q hqc hqt
  unfold parameterizedPosteriorDenominator denominatorSourceIntegrand
  exact posteriorDenominatorReal_eq_source_integral hqc hqt q.2.2

/-- The compact physical parameter cylinder. -/
def denominatorParameterCylinder (c₀ c₁ T R : ℝ) :
    Set PosteriorParameter :=
  Set.Icc c₀ c₁ ×ˢ (Set.Icc 0 T ×ˢ Metric.closedBall 0 R)

theorem denominatorParameterCylinder_isCompact (c₀ c₁ T R : ℝ) :
    IsCompact (denominatorParameterCylinder c₀ c₁ T R) := by
  unfold denominatorParameterCylinder
  exact isCompact_Icc.prod
    (isCompact_Icc.prod (isCompact_closedBall (0 : ℝ × ℝ) R))

theorem denominatorParameterCylinder_nonempty
    {c₀ c₁ T R : ℝ}
    (hc : c₀ ≤ c₁) (hT : 0 ≤ T) (hR : 0 ≤ R) :
    (denominatorParameterCylinder c₀ c₁ T R).Nonempty := by
  refine ⟨(c₀, (0, 0)), ?_⟩
  constructor
  · exact ⟨le_rfl, hc⟩
  · constructor
    · exact ⟨le_rfl, hT⟩
    · simpa [Metric.mem_closedBall] using hR

theorem parameterizedPosteriorDenominator_continuousOn_cylinder
    {κ c₀ c₁ T R : ℝ} (hc₀ : 0 < c₀) (hT : T < 1) :
    ContinuousOn (parameterizedPosteriorDenominator κ)
      (denominatorParameterCylinder c₀ c₁ T R) := by
  intro p hp
  exact (parameterizedPosteriorDenominator_continuousAt
    (hc₀.trans_le hp.1.1) (hp.2.1.2.trans_lt hT)).continuousWithinAt

theorem parameterizedPosteriorDenominator_pos_on_cylinder
    {κ c₀ c₁ T R : ℝ} (hc₀ : 0 < c₀) (hT : T < 1) :
    ∀ p ∈ denominatorParameterCylinder c₀ c₁ T R,
      0 < parameterizedPosteriorDenominator κ p := by
  intro p hp
  exact posteriorDenominatorReal_pos
    (hc₀.trans_le hp.1.1) (hp.2.1.2.trans_lt hT) p.2.2

/-- Joint continuity and pointwise positivity now instantiate the generic
compact positive quotient gate, producing a genuine uniform denominator
floor on the entire `(c,t,z)` cylinder. -/
theorem exists_uniform_positive_denominator_floor
    {κ c₀ c₁ T R : ℝ}
    (hc₀ : 0 < c₀) (hc : c₀ ≤ c₁)
    (hT₀ : 0 ≤ T) (hT : T < 1) (hR : 0 ≤ R) :
    ∃ m : ℝ≥0, 0 < m ∧
      ∀ p ∈ denominatorParameterCylinder c₀ c₁ T R,
        (m : ℝ) ≤ parameterizedPosteriorDenominator κ p := by
  exact exists_nnreal_uniform_positive_lower_bound
    (denominatorParameterCylinder_isCompact c₀ c₁ T R)
    (denominatorParameterCylinder_nonempty hc hT₀ hR)
    (parameterizedPosteriorDenominator_continuousOn_cylinder hc₀ hT)
    (parameterizedPosteriorDenominator_pos_on_cylinder hc₀ hT)

end

end VPSP.RadialTwistPosteriorDenominatorParameterContinuity

#print axioms VPSP.RadialTwistPosteriorDenominatorParameterContinuity.parameterizedPosteriorDenominator_continuousAt
#print axioms VPSP.RadialTwistPosteriorDenominatorParameterContinuity.exists_uniform_positive_denominator_floor
