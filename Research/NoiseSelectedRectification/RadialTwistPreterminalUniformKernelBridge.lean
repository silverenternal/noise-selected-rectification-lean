import Research.NoiseSelectedRectification.RadialTwistPreterminalRefreshLimitAtom
import Research.NoiseSelectedRectification.RadialTwistMidpointSmallNoiseCellIntegration

/-!
# Uniform compact-source zero-refresh kernel bridge on every preterminal slice

The midpoint phase analysis needs a special countable-fibre construction.  Its
Gaussian centre comparison, however, is not a midpoint phenomenon.  This file
extracts the part that is valid at every fixed preterminal time: after the
natural posterior-variance normalization, the OU centre displacement is
independent of time.  On a bounded source-energy set it gives a single
positive-noise to zero-refresh doubled-variance kernel bridge.

The theorem controls kernels only on a prescribed source-energy sublevel.  It
does not enumerate fibres, control the Gaussian source tail, or prove a
posterior-field or path limit.
-/

namespace VPSP.RadialTwistPreterminalUniformKernelBridge

open Filter Set Topology MeasureTheory
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.RadialTwistCoreJacobian
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistPositiveNoisePosterior
open VPSP.RadialTwistPosteriorDenominatorSpatialModulus
open VPSP.RadialTwistPreterminalRefreshLimitAtom
open VPSP.RadialTwistMidpointSmallNoiseCellIntegration

noncomputable section

/-- The exact centre-displacement penalty is bounded by a time-independent
compact-source budget.  The cancellation of `(1-t)^2` is important: this
bound is uniform over all individual preterminal slices, although it does not
by itself control the singular terminal limit. -/
theorem standardized_contracted_shift_le_source_energy
    {c t : ℝ} (hc : 0 < c) (hc1 : c < 1) (ht : t < 1)
    (κ : ℝ) (x : ℝ × ℝ) :
    radiusSquared
        (ouContractedInterpolation κ c t x - straightInterpolation κ t x) /
          (2 * ouPosteriorVariance c t) ≤
      c * radiusSquared x / 2 := by
  rw [standardized_contracted_shift_eq hc hc1 (ne_of_lt ht) κ x]
  have hsqrt : 0 ≤ Real.sqrt (1 - c) := Real.sqrt_nonneg _
  have hden : 1 ≤ (1 + Real.sqrt (1 - c)) ^ 2 := by
    nlinarith [sq_nonneg (Real.sqrt (1 - c))]
  have hnum : 0 ≤ c * radiusSquared x :=
    mul_nonneg hc.le (by unfold radiusSquared; positivity)
  have hden_pos : 0 < 2 * (1 + Real.sqrt (1 - c)) ^ 2 := by positivity
  calc
    c * radiusSquared x / (2 * (1 + Real.sqrt (1 - c)) ^ 2) ≤
        c * radiusSquared x / 2 := by
      exact div_le_div_of_nonneg_left hnum (by norm_num) (by nlinarith [hden])

/-- A compact-energy specialization of the standardized centre estimate.
Unlike an unscaled Euclidean perturbation estimate, its constant remains
valid at every fixed `t < 1` because the posterior variance carries the same
`(1-t)^2` factor. -/
theorem standardized_contracted_shift_le_compact_energy
    {c t R : ℝ} (hc : 0 < c) (hc1 : c < 1) (ht : t < 1)
    (κ : ℝ) (x : ℝ × ℝ)
    (hx : radiusSquared x ≤ R) :
    radiusSquared
        (ouContractedInterpolation κ c t x - straightInterpolation κ t x) /
          (2 * ouPosteriorVariance c t) ≤
      c * R / 2 := by
  have hbase := standardized_contracted_shift_le_source_energy hc hc1 ht κ x
  have hscale : 0 ≤ c / 2 := by positivity
  calc
    radiusSquared
        (ouContractedInterpolation κ c t x - straightInterpolation κ t x) /
          (2 * ouPosteriorVariance c t) ≤
        c * radiusSquared x / 2 := hbase
    _ = (c / 2) * radiusSquared x := by ring
    _ ≤ (c / 2) * R := mul_le_mul_of_nonneg_left hx hscale
    _ = c * R / 2 := by ring

/-- Explicit arbitrary-preterminal kernel bridge.  The reference kernel has
doubled variance and the only cost of the OU centre contraction is the
displayed, source-dependent exponential factor. -/
theorem contracted_kernel_le_zeroRefresh_doubleVariance_explicit
    {c t : ℝ} (hc : 0 < c) (hc1 : c < 1) (ht : t < 1)
    (κ : ℝ) (x target : ℝ × ℝ) :
    additiveGaussianKernelReal (ouPosteriorVariance c t)
        (ouContractedInterpolation κ c t x) target ≤
      2 * Real.exp (c * radiusSquared x / 2) *
        additiveGaussianKernelReal (2 * ouPosteriorVariance c t)
          (straightInterpolation κ t x) target := by
  apply additiveGaussianKernelReal_center_bridge
    (ouPosteriorVariance_pos hc ht)
  exact standardized_contracted_shift_le_source_energy hc hc1 ht κ x

/-- On a prescribed source-energy sublevel, all sufficiently small positive
refresh levels obey one time-independent kernel multiplier.  This is a
reusable compact preterminal estimate; tail and branch-summation work must be
supplied separately for any global zero-refresh conclusion. -/
theorem contracted_kernel_le_zeroRefresh_doubleVariance_compact
    {c t R : ℝ} (hc : 0 < c) (hc1 : c < 1) (ht : t < 1)
    (hR : 0 ≤ R) (κ : ℝ) (x target : ℝ × ℝ)
    (hx : radiusSquared x ≤ R) :
    additiveGaussianKernelReal (ouPosteriorVariance c t)
        (ouContractedInterpolation κ c t x) target ≤
      2 * Real.exp (R / 2) *
        additiveGaussianKernelReal (2 * ouPosteriorVariance c t)
          (straightInterpolation κ t x) target := by
  have hkernel := contracted_kernel_le_zeroRefresh_doubleVariance_explicit
    hc hc1 ht κ x target
  have hexp_arg : c * radiusSquared x / 2 ≤ R / 2 := by
    have hcompact : c * radiusSquared x / 2 ≤ c * R / 2 := by
      have hscale : 0 ≤ c / 2 := by positivity
      calc
        c * radiusSquared x / 2 = (c / 2) * radiusSquared x := by ring
        _ ≤ (c / 2) * R := mul_le_mul_of_nonneg_left hx hscale
        _ = c * R / 2 := by ring
    have hcontract : c * R / 2 ≤ R / 2 := by
      have hc_le : c ≤ 1 := le_of_lt hc1
      nlinarith
    exact hcompact.trans hcontract
  have hexp : Real.exp (c * radiusSquared x / 2) ≤ Real.exp (R / 2) :=
    Real.exp_le_exp.mpr hexp_arg
  have hkernel_nonneg : 0 ≤
      additiveGaussianKernelReal (2 * ouPosteriorVariance c t)
        (straightInterpolation κ t x) target := by
    exact additiveGaussianKernelReal_nonneg
      (mul_pos (by norm_num) (ouPosteriorVariance_pos hc ht)) _ _
  calc
    additiveGaussianKernelReal (ouPosteriorVariance c t)
        (ouContractedInterpolation κ c t x) target ≤
        2 * Real.exp (c * radiusSquared x / 2) *
          additiveGaussianKernelReal (2 * ouPosteriorVariance c t)
            (straightInterpolation κ t x) target := hkernel
    _ ≤ 2 * Real.exp (R / 2) *
          additiveGaussianKernelReal (2 * ouPosteriorVariance c t)
            (straightInterpolation κ t x) target := by
      gcongr

/-- The compact kernel bridge also transports through any measurable
source-energy-localized Gaussian integral.  This keeps the geometric kernel
instead of replacing it by a `c⁻¹` height estimate, and is therefore the
appropriate general-preterminal input for a later branch or tail argument. -/
theorem setIntegral_contracted_kernel_le_zeroRefresh_doubleVariance_compact
    {c t R : ℝ} (hc : 0 < c) (hc1 : c < 1) (ht : t < 1)
    (hR : 0 ≤ R) (κ : ℝ) (target : ℝ × ℝ) (S : Set (ℝ × ℝ))
    (hS : MeasurableSet S)
    (henergy : ∀ x ∈ S, radiusSquared x ≤ R) :
    ∫ x in S,
        additiveGaussianKernelReal (ouPosteriorVariance c t)
          (ouContractedInterpolation κ c t x) target ∂standardGaussianMeasure ≤
      2 * Real.exp (R / 2) *
        ∫ x in S,
          additiveGaussianKernelReal (2 * ouPosteriorVariance c t)
            (straightInterpolation κ t x) target ∂standardGaussianMeasure := by
  let C : ℝ := 2 * Real.exp (R / 2)
  let actual := fun x : ℝ × ℝ =>
    additiveGaussianKernelReal (ouPosteriorVariance c t)
      (ouContractedInterpolation κ c t x) target
  let reference := fun x : ℝ × ℝ =>
    additiveGaussianKernelReal (2 * ouPosteriorVariance c t)
      (straightInterpolation κ t x) target
  have hv : 0 < ouPosteriorVariance c t := ouPosteriorVariance_pos hc ht
  have hactual : Integrable actual standardGaussianMeasure := by
    exact additiveGaussianKernelReal_integrable_source hv κ c t target
  have href : Integrable reference standardGaussianMeasure := by
    have hzero := additiveGaussianKernelReal_integrable_source
      (v := 2 * ouPosteriorVariance c t) (mul_pos (by norm_num) hv) κ 0 t target
    simpa [reference, ouContractedInterpolation_zero] using hzero
  have hscaled : Integrable (fun x => C * reference x) standardGaussianMeasure :=
    href.const_mul C
  have hpoint : ∀ x ∈ S, actual x ≤ C * reference x := by
    intro x hx
    simpa [actual, reference, C] using
      contracted_kernel_le_zeroRefresh_doubleVariance_compact
        hc hc1 ht hR κ x target (henergy x hx)
  calc
    ∫ x in S, actual x ∂standardGaussianMeasure ≤
        ∫ x in S, C * reference x ∂standardGaussianMeasure :=
      setIntegral_mono_on hactual.integrableOn hscaled.integrableOn hS hpoint
    _ = C * ∫ x in S, reference x ∂standardGaussianMeasure := by
      rw [show (∫ x in S, C * reference x ∂standardGaussianMeasure) =
        ∫ x, C * reference x ∂(standardGaussianMeasure.restrict S) by rfl,
        MeasureTheory.integral_const_mul]
    _ = _ := by rfl

end

end VPSP.RadialTwistPreterminalUniformKernelBridge

#print axioms
  VPSP.RadialTwistPreterminalUniformKernelBridge.standardized_contracted_shift_le_source_energy
#print axioms
  VPSP.RadialTwistPreterminalUniformKernelBridge.contracted_kernel_le_zeroRefresh_doubleVariance_explicit
#print axioms
  VPSP.RadialTwistPreterminalUniformKernelBridge.contracted_kernel_le_zeroRefresh_doubleVariance_compact
#print axioms
  VPSP.RadialTwistPreterminalUniformKernelBridge.setIntegral_contracted_kernel_le_zeroRefresh_doubleVariance_compact
