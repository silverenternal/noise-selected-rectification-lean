import Research.NoiseSelectedRectification.PosteriorSeparationGate
import Research.NoiseSelectedRectification.RadialTwistPositiveNoiseNumerator

/-!
# Weighted separation gate for posterior numerators

A separated Gaussian denominator estimate is not by itself enough for a
velocity quotient, because the vector numerator contains the explicit factor
`(1-t)⁻¹`.  This file proves the corresponding first-moment estimate.  If a
source branch is separated by squared distance `delta`, its complete Bochner
numerator is bounded by the separated kernel profile times one Gaussian first
moment and the endpoint response factor.

This is an analytic gate, not an endpoint theorem: the caller must still prove
that the separated profile dominates the inverse endpoint gap and must supply
the actual branch separation.
-/

namespace VPSP.PosteriorWeightedSeparationGate

open Set MeasureTheory Filter Topology Asymptotics
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.GaussianRadialTwistProbability
open VPSP.GaussianRadialTwistFlow
open VPSP.RadialTwistCoreInjectivity
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistPositiveNoisePosterior
open VPSP.RadialTwistPositiveNoiseNumerator
open VPSP.OUPosteriorBoundaryLayer

noncomputable section

/-- The finite product-norm first moment of the standard planar Gaussian. -/
def standardGaussianProductNormFirstMoment : ℝ :=
  ∫ x : ℝ × ℝ, ‖x‖ ∂standardGaussianMeasure

theorem standardGaussianProductNormFirstMoment_nonneg :
    0 ≤ standardGaussianProductNormFirstMoment := by
  unfold standardGaussianProductNormFirstMoment
  exact integral_nonneg fun _ => norm_nonneg _

theorem standardGaussianProductNormFirstMoment_integrable :
    Integrable (fun x : ℝ × ℝ => ‖x‖) standardGaussianMeasure := by
  exact (position_memLp_two.integrable (by norm_num)).norm

/-- Real-valued Gaussian monotonicity, paired with the ENNReal denominator
version in `PosteriorSeparationGate`. -/
theorem additiveGaussianKernelReal_le_of_separation
    {c t delta : ℝ} (hc : 0 < c) (ht : t < 1)
    {m z : ℝ × ℝ} (hsep : delta ≤ radiusSquared (z - m)) :
    additiveGaussianKernelReal (ouPosteriorVariance c t) m z ≤
      posteriorKernelReal c t delta := by
  unfold additiveGaussianKernelReal posteriorKernelReal
  apply mul_le_mul_of_nonneg_left
  · rw [Real.exp_le_exp]
    have hv : 0 < 2 * ouPosteriorVariance c t :=
      mul_pos (by norm_num) (ouPosteriorVariance_pos hc ht)
    exact (div_le_div_iff_of_pos_right hv).2 (neg_le_neg hsep)
  · exact (inv_pos.mpr (mul_pos (mul_pos (by norm_num) Real.pi_pos)
      (ouPosteriorVariance_pos hc ht))).le

theorem posteriorKernelReal_anti
    {c t q r : ℝ} (hc : 0 < c) (ht : t < 1) (hqr : q ≤ r) :
    posteriorKernelReal c t r ≤ posteriorKernelReal c t q := by
  unfold posteriorKernelReal
  apply mul_le_mul_of_nonneg_left
  · rw [Real.exp_le_exp]
    have hv : 0 < 2 * ouPosteriorVariance c t :=
      mul_pos (by norm_num) (ouPosteriorVariance_pos hc ht)
    exact (div_le_div_iff_of_pos_right hv).2 (neg_le_neg hqr)
  · exact (inv_pos.mpr (mul_pos (mul_pos (by norm_num) Real.pi_pos)
      (ouPosteriorVariance_pos hc ht))).le

/-- Pointwise weighted-kernel estimate.  Unlike a denominator bound, this
retains both the Gaussian first-moment factor and `|(1-t)⁻¹|`. -/
theorem posteriorNumeratorIntegrand_norm_le_of_separation
    {κ c t delta : ℝ} (hc : 0 < c) (ht : t < 1)
    {z x : ℝ × ℝ}
    (hsep : delta ≤ radiusSquared
      (z - ouContractedInterpolation κ c t x)) :
    ‖posteriorNumeratorIntegrand κ c t z x‖ ≤
      (posteriorKernelReal c t delta * |(1 - t)⁻¹|) *
        (2 * ‖x‖ + ‖z‖) := by
  have hk0 : 0 ≤ additiveGaussianKernelReal (ouPosteriorVariance c t)
      (ouContractedInterpolation κ c t x) z := by
    unfold additiveGaussianKernelReal
    exact mul_nonneg
      (inv_pos.mpr (mul_pos (mul_pos (by norm_num) Real.pi_pos)
        (ouPosteriorVariance_pos hc ht))).le
      (Real.exp_pos _).le
  have hk := additiveGaussianKernelReal_le_of_separation hc ht hsep
  have hdisp : ‖affineRadialTwist κ x - z‖ ≤ 2 * ‖x‖ + ‖z‖ :=
    (norm_sub_le _ _).trans
      (add_le_add (norm_affineRadialTwist_le_two κ x) le_rfl)
  unfold posteriorNumeratorIntegrand
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg hk0]
  calc
    additiveGaussianKernelReal (ouPosteriorVariance c t)
          (ouContractedInterpolation κ c t x) z *
          (|(1 - t)⁻¹| * ‖affineRadialTwist κ x - z‖) ≤
        posteriorKernelReal c t delta *
          (|(1 - t)⁻¹| * (2 * ‖x‖ + ‖z‖)) := by
      gcongr
      exact (posteriorKernelReal_pos hc ht).le
    _ = (posteriorKernelReal c t delta * |(1 - t)⁻¹|) *
          (2 * ‖x‖ + ‖z‖) := by ring

/-- Complete bound for a separated source set.  No cutoff or bounded-source
assumption is used; the unbounded source coordinate is absorbed by the true
Gaussian first moment. -/
theorem norm_posteriorNumerator_restrict_le_of_ae_separation
    {κ c t delta : ℝ} (hc : 0 < c) (ht : t < 1)
    (z : ℝ × ℝ) (s : Set (ℝ × ℝ))
    (hsep : ∀ᵐ x ∂standardGaussianMeasure.restrict s,
      delta ≤ radiusSquared
        (z - ouContractedInterpolation κ c t x)) :
    ‖∫ x, posteriorNumeratorIntegrand κ c t z x
        ∂standardGaussianMeasure.restrict s‖ ≤
      (posteriorKernelReal c t delta * |(1 - t)⁻¹|) *
        (2 * standardGaussianProductNormFirstMoment + ‖z‖) := by
  let A : ℝ := posteriorKernelReal c t delta * |(1 - t)⁻¹|
  have hA : 0 ≤ A := mul_nonneg (posteriorKernelReal_pos hc ht).le (abs_nonneg _)
  have hg : Integrable (fun x : ℝ × ℝ => A * (2 * ‖x‖ + ‖z‖))
      (standardGaussianMeasure.restrict s) :=
    (((standardGaussianProductNormFirstMoment_integrable.const_mul 2).add
      (integrable_const ‖z‖)).const_mul A).restrict
  calc
    ‖∫ x, posteriorNumeratorIntegrand κ c t z x
        ∂standardGaussianMeasure.restrict s‖ ≤
      ∫ x, A * (2 * ‖x‖ + ‖z‖)
        ∂standardGaussianMeasure.restrict s :=
      norm_integral_le_of_norm_le hg <| hsep.mono fun x hx =>
        posteriorNumeratorIntegrand_norm_le_of_separation hc ht hx
    _ = A * (2 * (∫ x in s, ‖x‖ ∂standardGaussianMeasure) +
        ‖z‖ * (standardGaussianMeasure.restrict s).real Set.univ) := by
      rw [integral_const_mul]
      congr 1
      rw [integral_add]
      · rw [integral_const_mul, integral_const]
        ring
      · exact (standardGaussianProductNormFirstMoment_integrable.const_mul 2).restrict
      · exact (integrable_const ‖z‖)
    _ ≤ A * (2 * standardGaussianProductNormFirstMoment + ‖z‖) := by
      apply mul_le_mul_of_nonneg_left _ hA
      have hmoment : (∫ x in s, ‖x‖ ∂standardGaussianMeasure) ≤
          standardGaussianProductNormFirstMoment := by
        exact setIntegral_le_integral
          standardGaussianProductNormFirstMoment_integrable
          (Filter.Eventually.of_forall fun x => norm_nonneg x)
      have hmass : (standardGaussianMeasure.restrict s).real Set.univ ≤ 1 := by
        have hle : (standardGaussianMeasure.restrict s) Set.univ ≤
            standardGaussianMeasure Set.univ :=
          (Measure.restrict_le_self) Set.univ
        have htop : standardGaussianMeasure Set.univ ≠ (⊤ : ENNReal) := by simp
        have hreal := ENNReal.toReal_mono htop hle
        simpa [Measure.real] using hreal
      have hzmass : ‖z‖ * (standardGaussianMeasure.restrict s).real Set.univ ≤
          ‖z‖ := by
        simpa using mul_le_mul_of_nonneg_left hmass (norm_nonneg z)
      linarith

/-- Specialization to the complete outside branch. -/
theorem norm_outsidePosteriorNumerator_le_of_ae_separation
    {κ α c t delta : ℝ} (hc : 0 < c) (ht : t < 1)
    (z : ℝ × ℝ)
    (hsep : ∀ᵐ x ∂standardGaussianMeasure.restrict (radialCore κ α)ᶜ,
      delta ≤ radiusSquared
        (z - ouContractedInterpolation κ c t x)) :
    ‖outsidePosteriorNumerator κ α c t z‖ ≤
      (posteriorKernelReal c t delta * |(1 - t)⁻¹|) *
        (2 * standardGaussianProductNormFirstMoment + ‖z‖) := by
  exact norm_posteriorNumerator_restrict_le_of_ae_separation hc ht z
    (radialCore κ α)ᶜ hsep

/-- A fixed positive separation beats the explicit inverse endpoint gap.
This is the scalar endpoint fact required by the weighted numerator gate. -/
theorem fixedSeparatedKernel_mul_inverse_tendsto_zero
    {c q : ℝ} (hc : 0 < c) (hq : 0 < q) :
    Tendsto
      (fun ε : ℝ => posteriorKernelReal c (1 - ε) q * |ε⁻¹|)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hk := offDiagonalKernel_isLittleO_power_nhdsGT_zero hc hq 2
  have hmul := hk.mul_isBigO
    (isBigO_refl (fun ε : ℝ => ε⁻¹) (𝓝[>] (0 : ℝ)))
  have hleft :
      (fun ε : ℝ => posteriorKernelReal c (1 - ε) q * ε⁻¹) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun ε : ℝ => posteriorKernelReal c (1 - ε) q * |ε⁻¹|) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [abs_of_pos (inv_pos.mpr hε)]
  have hright :
      (fun ε : ℝ => ε ^ 2 * ε⁻¹) =ᶠ[𝓝[>] (0 : ℝ)] (fun ε : ℝ => ε) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε' : 0 < ε := hε
    field_simp [ne_of_gt hε']
  have hlittle :
      (fun ε : ℝ => posteriorKernelReal c (1 - ε) q * |ε⁻¹|)
        =o[𝓝[>] (0 : ℝ)] (fun ε : ℝ => ε) :=
    hmul.congr' hleft hright
  exact hlittle.tendsto_zero_of_tendsto (tendsto_id'.2 inf_le_left)

end

end VPSP.PosteriorWeightedSeparationGate

#print axioms VPSP.PosteriorWeightedSeparationGate.additiveGaussianKernelReal_le_of_separation
#print axioms VPSP.PosteriorWeightedSeparationGate.posteriorNumeratorIntegrand_norm_le_of_separation
#print axioms VPSP.PosteriorWeightedSeparationGate.norm_outsidePosteriorNumerator_le_of_ae_separation
#print axioms VPSP.PosteriorWeightedSeparationGate.fixedSeparatedKernel_mul_inverse_tendsto_zero
