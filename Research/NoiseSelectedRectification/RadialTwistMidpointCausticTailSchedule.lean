import Research.NoiseSelectedRectification.RadialTwistMidpointCausticTubeDecomposition
import Research.NoiseSelectedRectification.RadialTwistMidpointNoncausticCompactIntegral

/-!
# A scale-matched source-tail schedule for the midpoint caustic denominator

The compact noncaustic estimates naturally control the kernel after the
two-dimensional `epsilon^2` height cancellation.  A midpoint caustic circle
has codimension one, so its nontrivial denominator scale is only `epsilon`.
Consequently a fixed source cutoff is not uniformly sufficient: multiplying
the global `epsilon^2` tail estimate by `epsilon⁻¹` exposes a missing factor.

This file closes that scaling gap with the explicit squared-radius cutoff
`R(epsilon) = -4 log epsilon`.  For `0 < epsilon <= 1`, the Gaussian tail
equals `epsilon^2`, hence the true caustic-rescaled tail is `O(epsilon)`.
No caustic localization or posterior conclusion is assumed.
-/

namespace VPSP.RadialTwistMidpointCausticTailSchedule

open Filter Topology Set MeasureTheory
open VPSP.GaussianRadialTwistProbability
open VPSP.GaussianRadialTwistDifferential
open VPSP.RadialTwistMidpointCausticTubeDecomposition
open VPSP.RadialTwistMidpointNoncausticCompactIntegral
open VPSP.RadialTwistMidpointNoncausticCompactGap
open VPSP.RadialTwistPosteriorDenominatorSpatialModulus
open VPSP.RadialTwistPositiveNoiseVelocity
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistCausticLaw

noncomputable section

/-- Squared-radius cutoff that compensates for the codimension-one
`epsilon⁻¹` loss between the caustic and ambient kernel normalizations. -/
def causticTailRadius (ε : ℝ) : ℝ := -4 * Real.log ε

theorem causticTailRadius_nonneg
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    0 ≤ causticTailRadius ε := by
  unfold causticTailRadius
  have hlog := Real.log_nonpos hε.le hε1
  nlinarith

theorem exp_neg_causticTailRadius_div_two
    {ε : ℝ} (hε : 0 < ε) :
    Real.exp (-causticTailRadius ε / 2) = ε ^ 2 := by
  unfold causticTailRadius
  rw [show -(-4 * Real.log ε) / 2 = 2 * Real.log ε by ring]
  calc
    Real.exp (2 * Real.log ε) = Real.exp (Real.log ε) ^ 2 := by
      simpa using Real.exp_nat_mul (Real.log ε) 2
    _ = ε ^ 2 := by rw [Real.exp_log hε]

/-- The codimension-one rescaled denominator integrand is exactly
`epsilon⁻¹` times the ambient `epsilon^2`-rescaled kernel. -/
theorem midpointRescaledDenominatorIntegrand_eq_inv_mul
    {κ ε : ℝ} (hε : 0 < ε) (x : ℝ × ℝ) :
    midpointRescaledDenominatorIntegrand κ ε x =
      ε⁻¹ * rescaledContractedMidpointKernel κ ε x := by
  unfold midpointRescaledDenominatorIntegrand
  unfold rescaledContractedMidpointKernel
  field_simp [ne_of_gt hε]

/-- Exact scale conversion for every measurable source region. -/
theorem setIntegral_midpointRescaledDenominatorIntegrand_eq_inv_mul
    {κ ε : ℝ} (hε : 0 < ε) {S : Set (ℝ × ℝ)} :
    (∫ x in S, midpointRescaledDenominatorIntegrand κ ε x
        ∂standardGaussianMeasure) =
      ε⁻¹ * (∫ x in S, rescaledContractedMidpointKernel κ ε x
        ∂standardGaussianMeasure) := by
  simp_rw [midpointRescaledDenominatorIntegrand_eq_inv_mul hε]
  rw [integral_const_mul]

/-- The full source integral used by the tube decomposition is literally the
true posterior denominator at midpoint observation zero, multiplied by its
codimension-one normalization `epsilon`. -/
theorem integral_midpointRescaledDenominatorIntegrand_eq_posteriorDenominator
    {κ ε : ℝ} (hε : 0 < ε) :
    (∫ x, midpointRescaledDenominatorIntegrand κ ε x
        ∂standardGaussianMeasure) =
      ε * posteriorDenominatorReal κ (ε ^ 2) (1 / 2 : ℝ) 0 := by
  rw [posteriorDenominatorReal_eq_source_integral
    (sq_pos_of_pos hε) (by norm_num) 0]
  unfold midpointRescaledDenominatorIntegrand
  rw [integral_const_mul]

/-- On the logarithmically expanding source ball, the omitted far tail is
`O(epsilon)` at the true codimension-one caustic normalization.  This is the
scale-compatible tightness estimate needed by a full tube/complement
exhaustion. -/
theorem setIntegral_midpointRescaledDenominatorIntegrand_causticTail_le
    {κ ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (∫ x in closedRadialTail (causticTailRadius ε),
        midpointRescaledDenominatorIntegrand κ ε x
        ∂standardGaussianMeasure) ≤
      (2 / Real.pi) * ε := by
  rw [setIntegral_midpointRescaledDenominatorIntegrand_eq_inv_mul hε]
  have htail :=
    setIntegral_rescaledContractedMidpointKernel_closedRadialTail_le
      (κ := κ) (ε := ε) (R := causticTailRadius ε)
      (ne_of_gt hε) (causticTailRadius_nonneg hε hε1)
  calc
    ε⁻¹ * (∫ x in closedRadialTail (causticTailRadius ε),
        rescaledContractedMidpointKernel κ ε x
        ∂standardGaussianMeasure) ≤
        ε⁻¹ * ((2 / Real.pi) *
          Real.exp (-causticTailRadius ε / 2)) :=
      mul_le_mul_of_nonneg_left htail (inv_nonneg.mpr hε.le)
    _ = ε⁻¹ * ((2 / Real.pi) * ε ^ 2) := by
      rw [exp_neg_causticTailRadius_div_two hε]
    _ = (2 / Real.pi) * ε := by
      field_simp [ne_of_gt hε]

/-- The scale-matched source tail vanishes as refresh goes to zero from the
right. -/
theorem midpointRescaledDenominatorIntegrand_causticTail_tendsto_zero
    (κ : ℝ) :
    Tendsto
      (fun ε : ℝ =>
        ∫ x in closedRadialTail (causticTailRadius ε),
          midpointRescaledDenominatorIntegrand κ ε x
          ∂standardGaussianMeasure)
      (𝓝[>] 0) (𝓝 0) := by
  have hnonneg : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      0 ≤ ∫ x in closedRadialTail (causticTailRadius ε),
        midpointRescaledDenominatorIntegrand κ ε x
        ∂standardGaussianMeasure := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    apply integral_nonneg_of_ae
    exact Filter.Eventually.of_forall fun x => by
      unfold midpointRescaledDenominatorIntegrand
      exact mul_nonneg hε.le
        (additiveGaussianKernelReal_nonneg
          (ouPosteriorVariance_pos (sq_pos_of_pos hε) (by norm_num)) _ _)
  have hupper : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (∫ x in closedRadialTail (causticTailRadius ε),
          midpointRescaledDenominatorIntegrand κ ε x
          ∂standardGaussianMeasure) ≤ (2 / Real.pi) * ε := by
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)]
      with ε hε
    exact setIntegral_midpointRescaledDenominatorIntegrand_causticTail_le
      hε.1 hε.2
  have hlim : Tendsto (fun ε : ℝ => (2 / Real.pi) * ε)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul
      (tendsto_id.mono_left
        (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from inf_le_left)))
  exact squeeze_zero' hnonneg hupper hlim

end

end VPSP.RadialTwistMidpointCausticTailSchedule

#print axioms VPSP.RadialTwistMidpointCausticTailSchedule.causticTailRadius_nonneg
#print axioms VPSP.RadialTwistMidpointCausticTailSchedule.integral_midpointRescaledDenominatorIntegrand_eq_posteriorDenominator
#print axioms VPSP.RadialTwistMidpointCausticTailSchedule.setIntegral_midpointRescaledDenominatorIntegrand_causticTail_le
#print axioms VPSP.RadialTwistMidpointCausticTailSchedule.midpointRescaledDenominatorIntegrand_causticTail_tendsto_zero
