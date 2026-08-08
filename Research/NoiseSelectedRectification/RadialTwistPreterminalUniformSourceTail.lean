import Research.NoiseSelectedRectification.RadialTwistPreterminalSourceTailKernel

/-!
# Uniform preterminal source-tail control for the actual positive-refresh kernel

The positive-refresh source-tail estimate has the literal prefactor
`(2π (1-t)^2 c)⁻¹`.  This file makes the preterminal dependence explicit.
For `t ∈ [0,T]` with `T < 1`, the factor `(1-t)⁻²` is bounded by
`(1-T)⁻²`; choosing the energy radius `R(c)=2/c` then leaves the
beyond-all-orders scalar `c⁻¹ exp (-1/c)`.

Every statement below concerns the *actual* OU-contracted positive-refresh
kernel.  It does not assert a terminal-uniform estimate, identify a
zero-refresh posterior field, or hide the `(1-t)⁻²` factor.
-/

namespace VPSP.RadialTwistPreterminalUniformSourceTail

open Filter Set Topology MeasureTheory
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.RadialTwistCausticLaw
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistPositiveNoisePosterior
open VPSP.RadialTwistPosteriorDenominatorSpatialModulus
open VPSP.RadialTwistPreterminalSourceTailKernel
open VPSP.CausticGaussianTail

noncomputable section

/-- On a closed preterminal interval, the actual-tail prefactor at the
adaptive energy radius is bounded by a single time-independent scalar
majorant.  The surviving constant records the exact worst-case terminal gap
`1-T`; it is not valid when `T = 1`. -/
theorem adaptive_tail_prefactor_le_preterminal_majorant
    {T c t : ℝ} (hT : T < 1) (_ht0 : 0 ≤ t) (htT : t ≤ T) (hc : 0 < c) :
    (2 * Real.pi * ouPosteriorVariance c t)⁻¹ * Real.exp (-(2 / c) / 2) ≤
      (2 * Real.pi * (1 - T) ^ 2)⁻¹ * normalizedTail 1 1 c := by
  let d_t : ℝ := 2 * Real.pi * (1 - t) ^ 2
  let d_T : ℝ := 2 * Real.pi * (1 - T) ^ 2
  have hgap_T : 0 < 1 - T := sub_pos.mpr hT
  have hgap_t : 0 < 1 - t := by linarith
  have hgap_le : 1 - T ≤ 1 - t := by linarith
  have hsq_le : (1 - T) ^ 2 ≤ (1 - t) ^ 2 := by
    nlinarith [sq_nonneg ((1 - t) - (1 - T))]
  have hd_T : 0 < d_T := by
    dsimp [d_T]
    positivity
  have hd_t : 0 < d_t := by
    dsimp [d_t]
    positivity
  have hd_le : d_T ≤ d_t := by
    dsimp [d_T, d_t]
    exact mul_le_mul_of_nonneg_left hsq_le (by positivity)
  have hinv : d_t⁻¹ ≤ d_T⁻¹ := (inv_le_inv₀ hd_t hd_T).2 hd_le
  have hcinv : 0 ≤ c⁻¹ := (inv_pos.mpr hc).le
  have hscaled : d_t⁻¹ * c⁻¹ ≤ d_T⁻¹ * c⁻¹ :=
    mul_le_mul_of_nonneg_right hinv hcinv
  have hexp : 0 ≤ Real.exp (-1 / c) := Real.exp_nonneg _
  have hprod : (d_t⁻¹ * c⁻¹) * Real.exp (-1 / c) ≤
      (d_T⁻¹ * c⁻¹) * Real.exp (-1 / c) :=
    mul_le_mul_of_nonneg_right hscaled hexp
  have hvar_t : 2 * Real.pi * ouPosteriorVariance c t = d_t * c := by
    dsimp [d_t]
    unfold ouPosteriorVariance
    ring
  have harg : -(2 / c) / 2 = -1 / c := by
    field_simp [ne_of_gt hc]
  calc
    (2 * Real.pi * ouPosteriorVariance c t)⁻¹ * Real.exp (-(2 / c) / 2) =
        (d_t⁻¹ * c⁻¹) * Real.exp (-1 / c) := by
      rw [hvar_t, harg, mul_inv]
    _ ≤ (d_T⁻¹ * c⁻¹) * Real.exp (-1 / c) := hprod
    _ = (2 * Real.pi * (1 - T) ^ 2)⁻¹ * normalizedTail 1 1 c := by
      simp only [normalizedTail, pow_one, div_eq_mul_inv]
      dsimp [d_T]
      ring

/-- The time-independent adaptive-tail scalar majorant vanishes as the
positive refresh tends to zero.  Its constant depends on the chosen
preterminal horizon `T`, exactly through `(1-T)⁻²`. -/
theorem tendsto_adaptive_tail_preterminal_majorant_nhdsGT_zero
    {T : ℝ} (_hT : T < 1) :
    Tendsto
      (fun c : ℝ =>
        (2 * Real.pi * (1 - T) ^ 2)⁻¹ * normalizedTail 1 1 c)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have htail := tendsto_normalizedTail_nhdsGT_zero (a := (1 : ℝ)) (by norm_num) 1
  convert htail.const_mul (2 * Real.pi * (1 - T) ^ 2)⁻¹ using 1
  simp

/-- The compact-source multiplier in the existing doubled-variance bridge
does **not** share the adaptive source-tail decay.  At `R(c)=2/c` it is
`2 exp (1/c)` and diverges.  This formalizes the precise two-scale mismatch:
the bridge and the literal tail can be combined algebraically, but their
present estimates cannot be closed by simply inserting this adaptive radius.
It is a limitation of this proof route, not a nonexistence theorem for a
zero-refresh posterior limit. -/
theorem tendsto_adaptive_compact_bridge_multiplier_nhdsGT_atTop :
    Tendsto (fun c : ℝ => 2 * Real.exp ((2 / c) / 2))
      (𝓝[>] (0 : ℝ)) atTop := by
  have hbase : Tendsto (fun c : ℝ => Real.exp (c⁻¹))
      (𝓝[>] (0 : ℝ)) atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  have hscaled := hbase.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
  apply hscaled.congr'
  filter_upwards [self_mem_nhdsWithin] with c hc
  have hcpos : 0 < c := hc
  field_simp [ne_of_gt hcpos]

/-- Uniform filter form of the actual-kernel source-tail decay on a closed
preterminal time interval.  In particular, one refresh threshold works for
every `t ∈ [0,T]`; the theorem does not extend to a time interval touching
the terminal endpoint. -/
theorem eventually_uniform_actualKernel_closedRadialTail_adaptive_lt
    {κ T : ℝ} (hT : T < 1) (target : ℝ × ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ),
      ∀ t ∈ Set.Icc (0 : ℝ) T,
        |∫ x in closedRadialTail (2 / c),
          additiveGaussianKernelReal (ouPosteriorVariance c t)
            (ouContractedInterpolation κ c t x) target
            ∂standardGaussianMeasure| < ε := by
  let majorant : ℝ → ℝ := fun c =>
    (2 * Real.pi * (1 - T) ^ 2)⁻¹ * normalizedTail 1 1 c
  have hmajorant : Tendsto majorant (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [majorant] using tendsto_adaptive_tail_preterminal_majorant_nhdsGT_zero hT
  have hevent : ∀ᶠ c in 𝓝[>] (0 : ℝ), dist (majorant c) 0 < ε :=
    (Metric.tendsto_nhds.mp hmajorant) ε hε
  filter_upwards [hevent, self_mem_nhdsWithin] with c hsmall hc
  intro t ht
  have hcpos : 0 < c := hc
  have hR : 0 ≤ (2 : ℝ) / c := div_nonneg (by norm_num) hcpos.le
  have hbound := setIntegral_actualKernel_closedRadialTail_le_prefactor_mul_tail
    (κ := κ) hcpos (ht.2.trans_lt hT) hR target
  have hmajorize := hbound.trans
    (adaptive_tail_prefactor_le_preterminal_majorant hT ht.1 ht.2 hcpos)
  have hnonneg : 0 ≤ ∫ x in closedRadialTail (2 / c),
      additiveGaussianKernelReal (ouPosteriorVariance c t)
        (ouContractedInterpolation κ c t x) target
        ∂standardGaussianMeasure := by
    have hv : 0 < ouPosteriorVariance c t :=
      ouPosteriorVariance_pos hcpos (ht.2.trans_lt hT)
    exact setIntegral_nonneg (measurableSet_closedRadialTail (2 / c))
      (fun x _hx => additiveGaussianKernelReal_nonneg hv _ _)
  have hmajorant_nonneg : 0 ≤ majorant c := by
    dsimp [majorant, normalizedTail]
    positivity
  have hsmall' : majorant c < ε := by
    rw [← abs_of_nonneg hmajorant_nonneg]
    simpa [Real.dist_eq] using hsmall
  calc
    |∫ x in closedRadialTail (2 / c),
        additiveGaussianKernelReal (ouPosteriorVariance c t)
          (ouContractedInterpolation κ c t x) target
          ∂standardGaussianMeasure| =
        ∫ x in closedRadialTail (2 / c),
          additiveGaussianKernelReal (ouPosteriorVariance c t)
            (ouContractedInterpolation κ c t x) target
            ∂standardGaussianMeasure := abs_of_nonneg hnonneg
    _ ≤ majorant c := by simpa [majorant] using hmajorize
    _ < ε := hsmall'

/-- The preterminal actual-kernel tail bound is uniform not only in time but
also in the observation target.  This is a genuine consequence of retaining
the source Gaussian tail before any target-dependent posterior quotient is
formed: the scalar majorant contains no `target`.  It is consequently a
useful input for target-local numerator/denominator work, while still not a
quotient or zero-refresh field estimate. -/
theorem eventually_uniform_actualKernel_closedRadialTail_adaptive_lt_all_targets
    {κ T : ℝ} (hT : T < 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ),
      ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ target : ℝ × ℝ,
        |∫ x in closedRadialTail (2 / c),
          additiveGaussianKernelReal (ouPosteriorVariance c t)
            (ouContractedInterpolation κ c t x) target
            ∂standardGaussianMeasure| < ε := by
  let majorant : ℝ → ℝ := fun c =>
    (2 * Real.pi * (1 - T) ^ 2)⁻¹ * normalizedTail 1 1 c
  have hmajorant : Tendsto majorant (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [majorant] using tendsto_adaptive_tail_preterminal_majorant_nhdsGT_zero hT
  have hevent : ∀ᶠ c in 𝓝[>] (0 : ℝ), dist (majorant c) 0 < ε :=
    (Metric.tendsto_nhds.mp hmajorant) ε hε
  filter_upwards [hevent, self_mem_nhdsWithin] with c hsmall hc
  intro t ht target
  have hcpos : 0 < c := hc
  have hR : 0 ≤ (2 : ℝ) / c := div_nonneg (by norm_num) hcpos.le
  have hbound := setIntegral_actualKernel_closedRadialTail_le_prefactor_mul_tail
    (κ := κ) hcpos (ht.2.trans_lt hT) hR target
  have hmajorize := hbound.trans
    (adaptive_tail_prefactor_le_preterminal_majorant hT ht.1 ht.2 hcpos)
  have hnonneg : 0 ≤ ∫ x in closedRadialTail (2 / c),
      additiveGaussianKernelReal (ouPosteriorVariance c t)
        (ouContractedInterpolation κ c t x) target
        ∂standardGaussianMeasure := by
    have hv : 0 < ouPosteriorVariance c t :=
      ouPosteriorVariance_pos hcpos (ht.2.trans_lt hT)
    exact setIntegral_nonneg (measurableSet_closedRadialTail (2 / c))
      (fun x _hx => additiveGaussianKernelReal_nonneg hv _ _)
  have hmajorant_nonneg : 0 ≤ majorant c := by
    dsimp [majorant, normalizedTail]
    positivity
  have hsmall' : majorant c < ε := by
    rw [← abs_of_nonneg hmajorant_nonneg]
    simpa [Real.dist_eq] using hsmall
  calc
    |∫ x in closedRadialTail (2 / c),
        additiveGaussianKernelReal (ouPosteriorVariance c t)
          (ouContractedInterpolation κ c t x) target
          ∂standardGaussianMeasure| =
        ∫ x in closedRadialTail (2 / c),
          additiveGaussianKernelReal (ouPosteriorVariance c t)
            (ouContractedInterpolation κ c t x) target
            ∂standardGaussianMeasure := abs_of_nonneg hnonneg
    _ ≤ majorant c := by simpa [majorant] using hmajorize
    _ < ε := hsmall'

end

end VPSP.RadialTwistPreterminalUniformSourceTail

#print axioms
  VPSP.RadialTwistPreterminalUniformSourceTail.adaptive_tail_prefactor_le_preterminal_majorant
#print axioms
  VPSP.RadialTwistPreterminalUniformSourceTail.tendsto_adaptive_tail_preterminal_majorant_nhdsGT_zero
#print axioms
  VPSP.RadialTwistPreterminalUniformSourceTail.tendsto_adaptive_compact_bridge_multiplier_nhdsGT_atTop
#print axioms
  VPSP.RadialTwistPreterminalUniformSourceTail.eventually_uniform_actualKernel_closedRadialTail_adaptive_lt
#print axioms
  VPSP.RadialTwistPreterminalUniformSourceTail.eventually_uniform_actualKernel_closedRadialTail_adaptive_lt_all_targets
