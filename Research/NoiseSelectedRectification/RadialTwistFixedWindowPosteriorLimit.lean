import Research.NoiseSelectedRectification.RadialTwistLocalPosteriorRescaling
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Fixed-window posterior limits for the radial twist

This file closes the dominated-convergence step on one fixed boundary-layer
window.  The domination is not postulated at the level of the integrand: it
is derived from an explicit derivative bound on the compact source ball,
the mean-value inequality, and the global heights of the source and
boundary-layer Gaussian profiles.

The centered numerator is deliberately left as the integral of its genuine
linearized integrand.  No symmetry cancellation is used here.
-/

namespace VPSP.RadialTwistFixedWindowPosteriorLimit

open Set MeasureTheory Filter Topology
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.RadialTwistLocalCorePosterior
open VPSP.RadialTwistLocalPosteriorProfile
open VPSP.RadialTwistBoundaryLayerKernelProfile
open VPSP.RadialTwistLocalPosteriorRescaling
open VPSP.TranslatedDilatedGaussianMass

noncomputable section

/-- The limiting scalar weight on a fixed source chart. -/
def terminalLocalBoundaryLayerWeight
    (κ c : ℝ) (x0 ξ : ℝ × ℝ) : ℝ :=
  (standardGaussianDensity x0).toReal *
    boundaryLayerGaussianProfile c
      (radiusSquared (affineRadialTwistDerivative κ x0 ξ))

/-- The explicit common height bound for all positive-gap local weights. -/
def fixedWindowWeightBound (c : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * (2 * Real.pi * c)⁻¹

/-- A constant Bochner majorant after applying the fixed-ball derivative
bound `M` and the chart-radius bound `R`. -/
def fixedWindowNumeratorBound (c M R : ℝ) : ℝ :=
  fixedWindowWeightBound c * (M * R)

theorem measurableSet_xiBox (R : ℝ) : MeasurableSet (xiBox R) :=
  measurableSet_Icc.prod measurableSet_Icc

theorem finiteMeasure_restrict_xiBox (R : ℝ) :
    IsFiniteMeasure (volume.restrict (xiBox R)) := by
  constructor
  rw [Measure.restrict_apply_univ]
  exact (isCompact_Icc.prod isCompact_Icc).measure_lt_top

theorem standardGaussianDensity_toReal_le_height (z : ℝ × ℝ) :
    (standardGaussianDensity z).toReal ≤ (2 * Real.pi)⁻¹ := by
  unfold standardGaussianDensity
  rw [ENNReal.toReal_ofReal]
  · apply mul_le_of_le_one_right
    · positivity
    · rw [Real.exp_le_one_iff]
      unfold radiusSquared
      nlinarith [sq_nonneg z.1, sq_nonneg z.2]
  · positivity

theorem boundaryLayerGaussianProfile_nonneg {c q : ℝ}
    (hc : 0 < c) : 0 ≤ boundaryLayerGaussianProfile c q := by
  unfold boundaryLayerGaussianProfile
  positivity

theorem boundaryLayerGaussianProfile_le_height
    {c q : ℝ} (hc : 0 < c) (hq : 0 ≤ q) :
    boundaryLayerGaussianProfile c q ≤ (2 * Real.pi * c)⁻¹ := by
  unfold boundaryLayerGaussianProfile
  apply mul_le_of_le_one_right
  · positivity
  · rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) (by positivity)

theorem localBoundaryLayerWeight_nonneg
    {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε)
    (κ : ℝ) (x0 ξ : ℝ × ℝ) :
    0 ≤ localBoundaryLayerWeight κ c ε x0 ξ := by
  rw [localBoundaryLayerWeight, localBoundaryLayerKernel_eq_posteriorKernel]
  rw [boundaryLayerKernelProfile_exact (ne_of_gt hc) (ne_of_gt hε)]
  exact mul_nonneg ENNReal.toReal_nonneg
    (boundaryLayerGaussianProfile_nonneg hc)

/-- Explicit pointwise domination of every positive-gap scalar weight. -/
theorem norm_localBoundaryLayerWeight_le
    {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε)
    (κ : ℝ) (x0 ξ : ℝ × ℝ) :
    ‖localBoundaryLayerWeight κ c ε x0 ξ‖ ≤ fixedWindowWeightBound c := by
  rw [Real.norm_eq_abs, abs_of_nonneg
    (localBoundaryLayerWeight_nonneg hc hε κ x0 ξ)]
  rw [localBoundaryLayerWeight, localBoundaryLayerKernel_eq_posteriorKernel]
  rw [boundaryLayerKernelProfile_exact (ne_of_gt hc) (ne_of_gt hε)]
  unfold fixedWindowWeightBound
  exact mul_le_mul
    (standardGaussianDensity_toReal_le_height (x0 + ε • ξ))
    (boundaryLayerGaussianProfile_le_height hc (by
      unfold radiusSquared
      positivity))
    (boundaryLayerGaussianProfile_nonneg hc)
    (by positivity)

/-- Pointwise convergence of the true rescaled scalar weight. -/
theorem localBoundaryLayerWeight_tendsto
    {c : ℝ} (hc : 0 < c) (κ : ℝ) (x0 ξ : ℝ × ℝ) :
    Tendsto (fun ε : ℝ => localBoundaryLayerWeight κ c ε x0 ξ)
      (𝓝[>] (0 : ℝ))
      (𝓝 (terminalLocalBoundaryLayerWeight κ c x0 ξ)) := by
  have hdensity : Tendsto
      (fun ε : ℝ => (standardGaussianDensity (x0 + ε • ξ)).toReal)
      (𝓝[>] (0 : ℝ)) (𝓝 (standardGaussianDensity x0).toReal) := by
    have harg : Tendsto (fun ε : ℝ => x0 + ε • ξ)
        (𝓝[>] (0 : ℝ)) (𝓝 x0) := by
      have hcontinuous : ContinuousAt (fun ε : ℝ => x0 + ε • ξ) 0 := by
        fun_prop
      have hfull : Tendsto (fun ε : ℝ => x0 + ε • ξ)
          (𝓝 (0 : ℝ)) (𝓝 x0) := by
        simpa using hcontinuous.tendsto
      exact hfull.mono_left inf_le_left
    have hdenContinuous : Continuous
        (fun z : ℝ × ℝ => (standardGaussianDensity z).toReal) := by
      simpa using continuous_standardGaussianDensity_toReal_comp
        (0 : ℝ × ℝ) 1
    exact hdenContinuous.continuousAt.tendsto.comp harg
  have hkernel := boundaryLayerKernelProfile_tendsto hc κ x0 ξ
  have hproduct := hdensity.mul hkernel
  apply hproduct.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [localBoundaryLayerWeight, localBoundaryLayerKernel_eq_posteriorKernel]

/-- A compact-ball derivative bound gives an explicit, uniform secant bound
on the fixed chart for every `0 < ε ≤ 1`. -/
theorem norm_affineRadialTwistDifferenceQuotient_le
    {R M ε : ℝ} (hR : 0 ≤ R) (hM : 0 ≤ M)
    (hε : 0 < ε) (hεone : ε ≤ 1)
    (κ : ℝ) (x0 ξ : ℝ × ℝ)
    (hξ : ξ ∈ xiBox R)
    (hderiv : ∀ z ∈ Metric.closedBall x0 R,
      ‖affineRadialTwistDerivative κ z‖ ≤ M) :
    ‖affineRadialTwistDifferenceQuotient κ ε x0 ξ‖ ≤ M * R := by
  have hξnorm : ‖ξ‖ ≤ R := norm_le_of_mem_xiBox hξ
  have hx0 : x0 ∈ Metric.closedBall x0 R := Metric.mem_closedBall_self hR
  have hy : x0 + ε • ξ ∈ Metric.closedBall x0 R := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hscale : ‖ε • ξ‖ = ε * ‖ξ‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
    rw [add_sub_cancel_left, hscale]
    exact (mul_le_mul_of_nonneg_left hξnorm hε.le).trans
      (by nlinarith)
  have hmv := (convex_closedBall x0 R).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ => (hasFDerivAt_affineRadialTwist κ z).hasFDerivWithinAt)
    hderiv hx0 hy
  unfold affineRadialTwistDifferenceQuotient
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε)]
  have hstep : ‖affineRadialTwist κ (x0 + ε • ξ) -
      affineRadialTwist κ x0‖ ≤ M * (ε * ‖ξ‖) := by
    calc
      _ ≤ M * ‖(x0 + ε • ξ) - x0‖ := hmv
      _ = M * (ε * ‖ξ‖) := by rw [add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs, abs_of_pos hε]
  calc
    ε⁻¹ * ‖affineRadialTwist κ (x0 + ε • ξ) -
        affineRadialTwist κ x0‖
        ≤ ε⁻¹ * (M * (ε * ‖ξ‖)) :=
          mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr hε.le)
    _ = M * ‖ξ‖ := by field_simp [ne_of_gt hε]
    _ ≤ M * R := mul_le_mul_of_nonneg_left hξnorm hM

theorem integrableOn_constant_xiBox (R C : ℝ) :
    IntegrableOn (fun _ : ℝ × ℝ => C) (xiBox R) volume := by
  letI := finiteMeasure_restrict_xiBox R
  exact integrable_const C

theorem terminalLocalBoundaryLayerWeight_continuous
    (κ c : ℝ) (x0 : ℝ × ℝ) :
    Continuous (terminalLocalBoundaryLayerWeight κ c x0) := by
  unfold terminalLocalBoundaryLayerWeight boundaryLayerGaussianProfile
  have hderivative : Continuous
      (fun ξ : ℝ × ℝ => affineRadialTwistDerivative κ x0 ξ) :=
    (affineRadialTwistDerivative κ x0).continuous
  unfold radiusSquared
  fun_prop

/-- Fixed-window dominated convergence for the genuine rescaled local
denominator. -/
theorem rescaledLocalCorePosteriorDenominator_tendsto
    {c R : ℝ} (hc : 0 < c)
    (κ : ℝ) (x0 : ℝ × ℝ) :
    Tendsto
      (fun ε : ℝ => rescaledLocalCorePosteriorDenominator κ c ε x0 R)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ ξ in xiBox R,
        terminalLocalBoundaryLayerWeight κ c x0 ξ ∂volume)) := by
  have hmeas : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (localBoundaryLayerWeight κ c ε x0)
        (volume.restrict (xiBox R)) := by
    filter_upwards with ε
    exact (continuous_localBoundaryLayerWeight κ c ε x0).aestronglyMeasurable
  have hbound : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      ∀ᵐ ξ ∂volume.restrict (xiBox R),
        ‖localBoundaryLayerWeight κ c ε x0 ξ‖ ≤ fixedWindowWeightBound c := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact Filter.Eventually.of_forall
      (norm_localBoundaryLayerWeight_le hc hε κ x0)
  have hpointwise : ∀ᵐ ξ ∂volume.restrict (xiBox R),
      Tendsto (fun ε : ℝ => localBoundaryLayerWeight κ c ε x0 ξ)
        (𝓝[>] (0 : ℝ))
        (𝓝 (terminalLocalBoundaryLayerWeight κ c x0 ξ)) :=
    Filter.Eventually.of_forall (localBoundaryLayerWeight_tendsto hc κ x0)
  have hdom := tendsto_integral_filter_of_dominated_convergence
    (fun _ : ℝ × ℝ => fixedWindowWeightBound c)
    hmeas hbound (integrableOn_constant_xiBox R (fixedWindowWeightBound c))
    hpointwise
  simpa [rescaledLocalCorePosteriorDenominator, Measure.restrict_apply,
    measurableSet_xiBox R] using hdom

/-- The exact explicit eventual bound used for the centered numerator DCT. -/
theorem eventually_norm_centered_integrand_le
    {c R M : ℝ} (hc : 0 < c) (hR : 0 ≤ R) (hM : 0 ≤ M)
    (κ : ℝ) (x0 : ℝ × ℝ)
    (hderiv : ∀ z ∈ Metric.closedBall x0 R,
      ‖affineRadialTwistDerivative κ z‖ ≤ M) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ ξ ∈ xiBox R,
      ‖localBoundaryLayerWeight κ c ε x0 ξ •
        affineRadialTwistDifferenceQuotient κ ε x0 ξ‖ ≤
          fixedWindowNumeratorBound c M R := by
  filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hε
  intro ξ hξ
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul
    (norm_localBoundaryLayerWeight_le hc hε.1 κ x0 ξ)
    (norm_affineRadialTwistDifferenceQuotient_le hR hM hε.1 hε.2 κ x0 ξ hξ hderiv)
    (norm_nonneg _)
    (by unfold fixedWindowWeightBound; positivity)

/-- Fixed-window DCT for the centered rescaled numerator.  The result is the
integral of the linearized response; its value is intentionally not reduced
by symmetry in this module. -/
theorem centeredRescaledLocalCorePosteriorNumerator_tendsto
    {c R M : ℝ} (hc : 0 < c) (hR : 0 ≤ R) (hM : 0 ≤ M)
    (κ : ℝ) (x0 : ℝ × ℝ)
    (hderiv : ∀ z ∈ Metric.closedBall x0 R,
      ‖affineRadialTwistDerivative κ z‖ ≤ M) :
    Tendsto
      (fun ε : ℝ =>
        rescaledLocalCorePosteriorNumerator κ c ε x0 R -
          rescaledLocalCorePosteriorDenominator κ c ε x0 R •
            terminalBaseDrift κ c x0)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ ξ in xiBox R,
        terminalLocalBoundaryLayerWeight κ c x0 ξ •
          affineRadialTwistDerivative κ x0 ξ ∂volume)) := by
  have hmeas : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable
        (fun ξ => localBoundaryLayerWeight κ c ε x0 ξ •
          affineRadialTwistDifferenceQuotient κ ε x0 ξ)
        (volume.restrict (xiBox R)) := by
    filter_upwards with ε
    exact ((continuous_localBoundaryLayerWeight κ c ε x0).smul
      (continuous_affineRadialTwistDifferenceQuotient κ ε x0)).aestronglyMeasurable
  have hexplicit := eventually_norm_centered_integrand_le
    hc hR hM κ x0 hderiv
  have hbound : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      ∀ᵐ ξ ∂volume.restrict (xiBox R),
        ‖localBoundaryLayerWeight κ c ε x0 ξ •
          affineRadialTwistDifferenceQuotient κ ε x0 ξ‖ ≤
            fixedWindowNumeratorBound c M R := by
    filter_upwards [hexplicit] with ε hε
    filter_upwards [ae_restrict_mem (measurableSet_xiBox R)] with ξ hξ
    exact hε ξ hξ
  have hpointwise : ∀ᵐ ξ ∂volume.restrict (xiBox R),
      Tendsto
        (fun ε : ℝ => localBoundaryLayerWeight κ c ε x0 ξ •
          affineRadialTwistDifferenceQuotient κ ε x0 ξ)
        (𝓝[>] (0 : ℝ))
        (𝓝 (terminalLocalBoundaryLayerWeight κ c x0 ξ •
          affineRadialTwistDerivative κ x0 ξ)) := by
    filter_upwards with ξ
    exact (localBoundaryLayerWeight_tendsto hc κ x0 ξ).smul
      ((affineRadialTwistDifferenceQuotient_tendsto κ x0 ξ).mono_left
        (by
          apply inf_le_inf_left
          apply principal_mono.mpr
          intro ε hε
          simp only [mem_Ioi] at hε
          simp [ne_of_gt hε]))
  have hdom := tendsto_integral_filter_of_dominated_convergence
    (fun _ : ℝ × ℝ => fixedWindowNumeratorBound c M R)
    hmeas hbound
    (integrableOn_constant_xiBox R (fixedWindowNumeratorBound c M R))
    hpointwise
  have hintegral : Tendsto
      (fun ε : ℝ => ∫ ξ in xiBox R,
        localBoundaryLayerWeight κ c ε x0 ξ •
          affineRadialTwistDifferenceQuotient κ ε x0 ξ ∂volume)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ ξ in xiBox R,
        terminalLocalBoundaryLayerWeight κ c x0 ξ •
          affineRadialTwistDerivative κ x0 ξ ∂volume)) := by
    simpa using hdom
  apply hintegral.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (rescaledLocalCorePosteriorNumerator_sub_base
    (ne_of_gt hε) κ c x0 R).symm

end

end VPSP.RadialTwistFixedWindowPosteriorLimit

#print axioms VPSP.RadialTwistFixedWindowPosteriorLimit.rescaledLocalCorePosteriorDenominator_tendsto
#print axioms VPSP.RadialTwistFixedWindowPosteriorLimit.centeredRescaledLocalCorePosteriorNumerator_tendsto
