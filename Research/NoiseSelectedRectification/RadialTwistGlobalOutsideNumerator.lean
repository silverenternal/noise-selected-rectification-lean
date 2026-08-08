import Research.NoiseSelectedRectification.RadialTwistGlobalTerminalSeparation
import Research.NoiseSelectedRectification.PosteriorWeightedSeparationGate

/-!
# Global weighted outside numerator for the radial twist

The exact Euclidean-radius separation of the radial twist is inserted into
the weighted posterior-numerator gate.  This controls the complete unbounded
outside branch by one explicit scalar profile; unlike the earlier denominator
estimate, the bound retains the dangerous `(1-t)⁻¹` response factor.

The remaining endpoint step is now scalar: prove that the separated Gaussian
profile, whose gap converges to a positive terminal value, dominates that
inverse factor.  No compact/tail cutoff or source truncation is hidden here.
-/

namespace VPSP.RadialTwistGlobalOutsideNumerator

open Set MeasureTheory Filter Topology
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.RadialTwistCoreInjectivity
open VPSP.RadialTwistCorePosteriorGate
open VPSP.RadialTwistCoreInteriorMargin
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistPositiveNoiseNumerator
open VPSP.RadialTwistGlobalTerminalSeparation
open VPSP.PosteriorWeightedSeparationGate
open VPSP.OUPosteriorBoundaryLayer

noncomputable section

/-- The complete outside Bochner numerator inherits the global radial gap.
The right side is finite and contains the endpoint singular factor visibly. -/
theorem norm_outsidePosteriorNumerator_le_global_separation
    {κ α c t Q δ : ℝ} {x0 : ℝ × ℝ}
    (hQdef : Q = coreThreshold κ α)
    (hQδ : 0 ≤ Q - δ) (hδ : 0 < δ)
    (hc : 0 < c) (hc1 : c ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hcoef : 0 ≤ t - (1 - t) * ouRetainedScale c)
    (hgap : 0 ≤ globalContractedRadialGap c t Q δ)
    (hmargin : radiusSquared x0 ≤ Q - δ) :
    ‖outsidePosteriorNumerator κ α c t
        (ouContractedInterpolation κ c t x0)‖ ≤
      (posteriorKernelReal c t
          (globalContractedRadialGap c t Q δ ^ 2) * |(1 - t)⁻¹|) *
        (2 * standardGaussianProductNormFirstMoment +
          ‖ouContractedInterpolation κ c t x0‖) := by
  apply norm_outsidePosteriorNumerator_le_of_ae_separation hc ht1
  filter_upwards [ae_restrict_mem
    (VPSP.RadialTwistCoreOverlap.isClosed_radialCore κ α).measurableSet.compl]
    with x hx
  exact radiusSquared_contracted_global_outside_lower hQdef hQδ hδ hc.le hc1
    ht0 ht1.le hcoef hgap hmargin hx

/-- The variable global-gap profile, including the inverse endpoint response,
vanishes.  This is stronger than denominator suppression and closes the
scalar analytic part of the complete outside numerator. -/
theorem globalGapKernel_mul_inverse_tendsto_zero
    (c : ℝ) {Q δ : ℝ} (hc : 0 < c)
    (hQδ : 0 ≤ Q - δ) (hδ : 0 < δ) :
    Tendsto
      (fun ε : ℝ =>
        posteriorKernelReal c (1 - ε)
            (globalContractedRadialGap c (1 - ε) Q δ ^ 2) * |ε⁻¹|)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 0) := by
  let L := Real.sqrt Q - Real.sqrt (Q - δ)
  let q := (L / 2) ^ 2
  have hL : 0 < L := by
    exact terminalRadialGap_pos hQδ hδ
  have hq : 0 < q := by
    dsimp [q]
    positivity
  have hgap_tendsto : Tendsto
      (fun ε : ℝ => globalContractedRadialGap c (1 - ε) Q δ)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 L) := by
    have hcontinuous : ContinuousAt
        (fun ε : ℝ => globalContractedRadialGap c (1 - ε) Q δ) 0 := by
      unfold globalContractedRadialGap
      fun_prop
    simpa [L] using
      (hcontinuous.continuousWithinAt (s := Set.Ioi (0 : ℝ))).tendsto
  have hhalf : L / 2 < L := by linarith
  have heventGap : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      L / 2 < globalContractedRadialGap c (1 - ε) Q δ :=
    hgap_tendsto.eventually (Ioi_mem_nhds hhalf)
  have hfixed := fixedSeparatedKernel_mul_inverse_tendsto_zero hc hq
  apply squeeze_zero'
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε' : 0 < ε := hε
    exact mul_nonneg (posteriorKernelReal_pos hc (by linarith)).le (abs_nonneg _)
  · filter_upwards [self_mem_nhdsWithin, heventGap] with ε hε hgapε
    have hε' : 0 < ε := hε
    have hqgap : q ≤ globalContractedRadialGap c (1 - ε) Q δ ^ 2 := by
      dsimp [q]
      nlinarith
    exact mul_le_mul_of_nonneg_right
      (posteriorKernelReal_anti hc (by linarith) hqgap) (abs_nonneg _)
  · exact hfixed

/-- The complete weighted outside numerator tends to zero at the reached
contracted centre.  This closes the outside-numerator obstruction for a
strict interior radial source point; it does not control the core annulus or
an independently moving rectification characteristic. -/
theorem outsidePosteriorNumerator_tendsto_zero_at_contractedCentre
    {κ α c Q δ : ℝ} {x0 : ℝ × ℝ}
    (hQdef : Q = coreThreshold κ α)
    (hQδ : 0 ≤ Q - δ) (hδ : 0 < δ)
    (hc : 0 < c) (hc1 : c ≤ 1)
    (hmargin : radiusSquared x0 ≤ Q - δ) :
    Tendsto
      (fun ε : ℝ => outsidePosteriorNumerator κ α c (1 - ε)
        (ouContractedInterpolation κ c (1 - ε) x0))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 0) := by
  let gapProfile : ℝ → ℝ := fun ε =>
    globalContractedRadialGap c (1 - ε) Q δ
  let coefficient : ℝ → ℝ := fun ε =>
    (1 - ε) - ε * ouRetainedScale c
  have hgap0 : 0 < gapProfile 0 := by
    dsimp [gapProfile]
    simpa using terminalRadialGap_pos hQδ hδ
  have hcoef0 : 0 < coefficient 0 := by simp [coefficient]
  have hgapContinuous : ContinuousAt gapProfile 0 := by
    dsimp [gapProfile, globalContractedRadialGap]
    fun_prop
  have hcoefContinuous : ContinuousAt coefficient 0 := by
    dsimp [coefficient]
    fun_prop
  have hgapEvent : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      0 ≤ gapProfile ε :=
    (hgapContinuous.continuousWithinAt.tendsto.eventually
      (Ioi_mem_nhds hgap0)).mono fun _ h => h.le
  have hcoefEvent : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      0 ≤ coefficient ε :=
    (hcoefContinuous.continuousWithinAt.tendsto.eventually
      (Ioi_mem_nhds hcoef0)).mono fun _ h => h.le
  have hepsilonLtOne : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ε < 1 :=
    Filter.Eventually.filter_mono inf_le_left
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hprofile := globalGapKernel_mul_inverse_tendsto_zero c hc hQδ hδ
  have hmoment : Tendsto
      (fun ε : ℝ =>
        2 * standardGaussianProductNormFirstMoment +
          ‖ouContractedInterpolation κ c (1 - ε) x0‖)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (𝓝 (2 * standardGaussianProductNormFirstMoment +
        ‖ouContractedInterpolation κ c 1 x0‖)) := by
    have hcontinuous : ContinuousAt
        (fun ε : ℝ =>
          2 * standardGaussianProductNormFirstMoment +
            ‖ouContractedInterpolation κ c (1 - ε) x0‖) 0 := by
      unfold ouContractedInterpolation
      fun_prop
    simpa using hcontinuous.continuousWithinAt.tendsto
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero'
  · exact Filter.Eventually.of_forall fun _ => norm_nonneg _
  · filter_upwards [self_mem_nhdsWithin, hepsilonLtOne, hgapEvent, hcoefEvent]
      with ε hε hε1 hgapε hcoefε
    have hε0 : 0 < ε := hε
    have hcoefActual :
        0 ≤ 1 - ε - (1 - (1 - ε)) * ouRetainedScale c := by
      simpa [coefficient] using hcoefε
    have hgapActual :
        0 ≤ globalContractedRadialGap c (1 - ε) Q δ := by
      simpa [gapProfile] using hgapε
    simpa using
      norm_outsidePosteriorNumerator_le_global_separation hQdef hQδ hδ hc hc1
        (by linarith) (by linarith) hcoefActual hgapActual hmargin
  · convert hprofile.mul hmoment using 1 <;> simp

end

end VPSP.RadialTwistGlobalOutsideNumerator

#print axioms VPSP.RadialTwistGlobalOutsideNumerator.norm_outsidePosteriorNumerator_le_global_separation
#print axioms VPSP.RadialTwistGlobalOutsideNumerator.globalGapKernel_mul_inverse_tendsto_zero
#print axioms VPSP.RadialTwistGlobalOutsideNumerator.outsidePosteriorNumerator_tendsto_zero_at_contractedCentre
