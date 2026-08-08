import Research.NoiseSelectedRectification.RadialTwistPreterminalUniformKernelBridge
import Research.NoiseSelectedRectification.RadialTwistCausticLaw
import Research.NoiseSelectedRectification.CausticGaussianTail

/-!
# Exact Gaussian source-tail bound for the positive preterminal kernel

The arbitrary-preterminal kernel bridge controls a bounded source-energy
region.  This companion file records the complementary, literal source-tail
estimate for the actual positive-refresh kernel.  It retains the exact planar
Gaussian tail mass instead of replacing source tails by an unstated compact
truncation.

The prefactor still contains the posterior variance.  Therefore this is a
tail ingredient for a two-scale argument, not a refresh-uniform field bound
by itself.
-/

namespace VPSP.RadialTwistPreterminalSourceTailKernel

open Set MeasureTheory
open Filter Topology
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.RadialTwistCausticLaw
open VPSP.RadialTwistCoreJacobian
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistPositiveNoisePosterior
open VPSP.RadialTwistPosteriorDenominatorSpatialModulus
open VPSP.RadialTwistPreterminalUniformKernelBridge
open VPSP.CausticGaussianTail

noncomputable section

/-- The actual positive-refresh likelihood on a literal radial source tail is
bounded by its exact Gaussian probability mass times the genuine kernel
prefactor.  No target separation is assumed, so the inverse-variance factor
is retained explicitly. -/
theorem setIntegral_actualKernel_closedRadialTail_le_prefactor_mul_tail
    {κ c t R : ℝ} (hc : 0 < c) (ht : t < 1) (hR : 0 ≤ R)
    (target : ℝ × ℝ) :
    (∫ x in closedRadialTail R,
      additiveGaussianKernelReal (ouPosteriorVariance c t)
        (ouContractedInterpolation κ c t x) target
        ∂standardGaussianMeasure) ≤
      (2 * Real.pi * ouPosteriorVariance c t)⁻¹ * Real.exp (-R / 2) := by
  let v := ouPosteriorVariance c t
  let K : (ℝ × ℝ) → ℝ := fun x =>
    additiveGaussianKernelReal v (ouContractedInterpolation κ c t x) target
  let P : ℝ := (2 * Real.pi * v)⁻¹
  have hv : 0 < v := ouPosteriorVariance_pos hc ht
  have hK : Integrable K standardGaussianMeasure := by
    simpa [K, v] using additiveGaussianKernelReal_integrable_source hv κ c t target
  have hP : IntegrableOn (fun _x : ℝ × ℝ => P)
      (closedRadialTail R) standardGaussianMeasure := integrableOn_const
  have hmono := setIntegral_mono_on hK.integrableOn hP
    (measurableSet_closedRadialTail R) (fun x _hx => by
      simpa [K, P] using additiveGaussianKernelReal_le_prefactor hv
        (ouContractedInterpolation κ c t x) target)
  calc
    (∫ x in closedRadialTail R, K x ∂standardGaussianMeasure) ≤
        ∫ _x in closedRadialTail R, P ∂standardGaussianMeasure := hmono
    _ = P * (standardGaussianMeasure (closedRadialTail R)).toReal := by
      rw [setIntegral_const]
      simp [Measure.real, mul_comm]
    _ = P * Real.exp (-R / 2) := by
      rw [standardGaussianMeasure_closedRadialTail R hR,
        ENNReal.toReal_ofReal (Real.exp_nonneg _)]
    _ = _ := by rfl

/-- Pairing the compact-source kernel bridge with the exact tail estimate
gives an honest split of the positive-refresh source integral.  The first
term retains the zero-refresh doubled-variance geometry; the second retains
the inverse-variance prefactor.  This is the correct starting point for a
later adaptive choice of `R(c,t)`. -/
theorem actualKernel_source_split_le_compactBridge_add_tail
    {κ c t R : ℝ} (hc : 0 < c) (hc1 : c < 1) (ht : t < 1) (hR : 0 ≤ R)
    (target : ℝ × ℝ) :
    (∫ x in {x | radiusSquared x ≤ R},
      additiveGaussianKernelReal (ouPosteriorVariance c t)
        (ouContractedInterpolation κ c t x) target
        ∂standardGaussianMeasure) +
      (∫ x in closedRadialTail R,
        additiveGaussianKernelReal (ouPosteriorVariance c t)
          (ouContractedInterpolation κ c t x) target
          ∂standardGaussianMeasure) ≤
      2 * Real.exp (R / 2) *
        (∫ x in {x | radiusSquared x ≤ R},
          additiveGaussianKernelReal (2 * ouPosteriorVariance c t)
            (straightInterpolation κ t x) target
            ∂standardGaussianMeasure) +
      (2 * Real.pi * ouPosteriorVariance c t)⁻¹ * Real.exp (-R / 2) := by
  let S : Set (ℝ × ℝ) := {x | radiusSquared x ≤ R}
  have hS : MeasurableSet S := by
    have hradius : Continuous radiusSquared := by
      unfold radiusSquared
      fun_prop
    dsimp [S]
    exact (isClosed_le hradius continuous_const).measurableSet
  have hcompact := setIntegral_contracted_kernel_le_zeroRefresh_doubleVariance_compact
    hc hc1 ht hR κ target S hS (fun x hx => hx)
  have htail := setIntegral_actualKernel_closedRadialTail_le_prefactor_mul_tail
    (κ := κ) hc ht hR target
  exact add_le_add hcompact htail

/-- The compact bridge and literal tail bound control the **entire** actual
positive-refresh source integral.  The proof partitions the source into the
energy sublevel and the part of its tail outside that sublevel; it does not
discard or double-count a boundary contribution. -/
theorem integral_actualKernel_le_compactBridge_add_tail
    {κ c t R : ℝ} (hc : 0 < c) (hc1 : c < 1) (ht : t < 1) (hR : 0 ≤ R)
    (target : ℝ × ℝ) :
    (∫ x,
      additiveGaussianKernelReal (ouPosteriorVariance c t)
        (ouContractedInterpolation κ c t x) target
        ∂standardGaussianMeasure) ≤
      2 * Real.exp (R / 2) *
        (∫ x in {x | radiusSquared x ≤ R},
          additiveGaussianKernelReal (2 * ouPosteriorVariance c t)
            (straightInterpolation κ t x) target
            ∂standardGaussianMeasure) +
      (2 * Real.pi * ouPosteriorVariance c t)⁻¹ * Real.exp (-R / 2) := by
  let S : Set (ℝ × ℝ) := {x | radiusSquared x ≤ R}
  let T : Set (ℝ × ℝ) := closedRadialTail R
  let K : (ℝ × ℝ) → ℝ := fun x =>
    additiveGaussianKernelReal (ouPosteriorVariance c t)
      (ouContractedInterpolation κ c t x) target
  have hv : 0 < ouPosteriorVariance c t := ouPosteriorVariance_pos hc ht
  have hK : Integrable K standardGaussianMeasure := by
    simpa [K] using additiveGaussianKernelReal_integrable_source hv κ c t target
  have hS : MeasurableSet S := by
    have hradius : Continuous radiusSquared := by
      unfold radiusSquared
      fun_prop
    dsimp [S]
    exact (isClosed_le hradius continuous_const).measurableSet
  have hT : MeasurableSet T := by
    simpa [T] using measurableSet_closedRadialTail R
  have hcover : (Set.univ : Set (ℝ × ℝ)) = S ∪ T := by
    ext x
    simp only [mem_univ, mem_union, S, T, mem_setOf_eq]
    constructor
    · intro _
      by_cases hx : radiusSquared x ≤ R
      · exact Or.inl hx
      · exact Or.inr (show x ∈ closedRadialTail R from le_of_not_ge hx)
    · intro _
      trivial
  have htail_mono : (∫ x in T \ S, K x ∂standardGaussianMeasure) ≤
      ∫ x in T, K x ∂standardGaussianMeasure := by
    apply setIntegral_mono_set hK.integrableOn
    · filter_upwards with x
      exact additiveGaussianKernelReal_nonneg hv _ _
    · filter_upwards with x hx
      exact hx.1
  have hunion : (∫ x in S ∪ T, K x ∂standardGaussianMeasure) =
      (∫ x in S, K x ∂standardGaussianMeasure) +
        ∫ x in T \ S, K x ∂standardGaussianMeasure := by
    rw [← union_sdiff_self]
    exact setIntegral_union disjoint_sdiff_right (hT.diff hS)
      hK.integrableOn hK.integrableOn
  have hsplit := actualKernel_source_split_le_compactBridge_add_tail
    (κ := κ) hc hc1 ht hR target
  calc
    (∫ x, K x ∂standardGaussianMeasure) =
        ∫ x in S ∪ T, K x ∂standardGaussianMeasure := by
          rw [← hcover, setIntegral_univ]
    _ = (∫ x in S, K x ∂standardGaussianMeasure) +
        ∫ x in T \ S, K x ∂standardGaussianMeasure := hunion
    _ ≤ (∫ x in S, K x ∂standardGaussianMeasure) +
        ∫ x in T, K x ∂standardGaussianMeasure := by
          exact add_le_add_right htail_mono _
    _ ≤ _ := by
      simpa [S, T, K] using hsplit

/-- On every fixed preterminal time slice, the literal source tail at the
adaptive energy radius `R(c)=2/c` vanishes as the refresh goes to zero.  The
statement is deliberately only fixed-time: it exposes the factor
`(1-t)⁻²` instead of silently claiming a terminal-uniform estimate. -/
theorem tendsto_adaptive_source_tail_prefactor_nhdsGT_zero
    {t : ℝ} (ht : t < 1) :
    Tendsto
      (fun c : ℝ =>
        (2 * Real.pi * ouPosteriorVariance c t)⁻¹ * Real.exp (-(2 / c) / 2))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hscale : 0 < 2 * Real.pi * (1 - t) ^ 2 := by
    positivity
  have htail := tendsto_normalizedTail_nhdsGT_zero (a := (1 : ℝ)) (by norm_num) 1
  have hscaled := htail.const_mul (2 * Real.pi * (1 - t) ^ 2)⁻¹
  have hscaled0 : Tendsto
      (fun c : ℝ => (2 * Real.pi * (1 - t) ^ 2)⁻¹ * normalizedTail 1 1 c)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using hscaled
  apply hscaled0.congr'
  filter_upwards [self_mem_nhdsWithin] with c hc
  have hc0 : c ≠ 0 := ne_of_gt hc
  have hscale0 : 2 * Real.pi * (1 - t) ^ 2 ≠ 0 := ne_of_gt hscale
  simp only [CausticGaussianTail.normalizedTail, pow_one, div_eq_mul_inv]
  unfold ouPosteriorVariance
  field_simp [hc0, hscale0]

/-- The exact positive-refresh source-tail integral therefore disappears on
each fixed preterminal slice under the same adaptive energy schedule.  This
is an actual-kernel result, not a formal tail proxy. -/
theorem tendsto_setIntegral_actualKernel_closedRadialTail_adaptive_nhdsGT_zero
    {κ t : ℝ} (ht : t < 1) (target : ℝ × ℝ) :
    Tendsto
      (fun c : ℝ =>
        ∫ x in closedRadialTail (2 / c),
          additiveGaussianKernelReal (ouPosteriorVariance c t)
            (ouContractedInterpolation κ c t x) target
            ∂standardGaussianMeasure)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let g : ℝ → ℝ := fun c =>
    (2 * Real.pi * ouPosteriorVariance c t)⁻¹ * Real.exp (-(2 / c) / 2)
  apply squeeze_zero'
  · filter_upwards [self_mem_nhdsWithin] with c hc
    have hv : 0 < ouPosteriorVariance c t := ouPosteriorVariance_pos hc ht
    exact setIntegral_nonneg (measurableSet_closedRadialTail (2 / c))
      (fun x _ => additiveGaussianKernelReal_nonneg hv _ _)
  · filter_upwards [self_mem_nhdsWithin] with c hc
    have hR : 0 ≤ (2 : ℝ) / c := div_nonneg (by norm_num) hc.le
    have hbound := setIntegral_actualKernel_closedRadialTail_le_prefactor_mul_tail
      (κ := κ) hc ht hR target
    change _ ≤ g c
    exact hbound
  · simpa [g] using tendsto_adaptive_source_tail_prefactor_nhdsGT_zero ht

end

end VPSP.RadialTwistPreterminalSourceTailKernel

#print axioms
  VPSP.RadialTwistPreterminalSourceTailKernel.setIntegral_actualKernel_closedRadialTail_le_prefactor_mul_tail
#print axioms
  VPSP.RadialTwistPreterminalSourceTailKernel.actualKernel_source_split_le_compactBridge_add_tail
#print axioms
  VPSP.RadialTwistPreterminalSourceTailKernel.integral_actualKernel_le_compactBridge_add_tail
#print axioms
  VPSP.RadialTwistPreterminalSourceTailKernel.tendsto_adaptive_source_tail_prefactor_nhdsGT_zero
#print axioms
  VPSP.RadialTwistPreterminalSourceTailKernel.tendsto_setIntegral_actualKernel_closedRadialTail_adaptive_nhdsGT_zero
