import Research.NoiseSelectedRectification.RadialTwistGlobalTerminalSeparation
import Research.NoiseSelectedRectification.PosteriorWeightedSeparationGate

/-!
# Vanishing complete outside denominator

The radial terminal gap separates every source point outside a strict core
from the contracted centre of an interior source point.  This file turns that
geometric separation into a genuine endpoint limit for the complete outside
posterior denominator.  The proof stays in the real scalar profile after an
explicit finite `ENNReal.toReal` comparison; no quotient by the outside mass
is formed.
-/

namespace VPSP.RadialTwistGlobalOutsideDenominator

open Set MeasureTheory Filter Topology
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.RadialTwistCoreInjectivity
open VPSP.RadialTwistCoreInteriorMargin
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistPositiveNoisePosterior
open VPSP.RadialTwistPositiveNoiseVelocity
open VPSP.RadialTwistGlobalTerminalSeparation
open VPSP.PosteriorSeparationGate
open VPSP.PosteriorWeightedSeparationGate
open VPSP.OUPosteriorBoundaryLayer

noncomputable section

/-- Real form of the global separated-kernel denominator estimate. -/
theorem outsidePosteriorDenominatorReal_le_global_separation
    {κ α c t Q δ : ℝ} {x0 : ℝ × ℝ}
    (hQdef : Q = coreThreshold κ α)
    (hQδ : 0 ≤ Q - δ) (hδ : 0 < δ)
    (hc : 0 < c) (hc1 : c ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hcoef : 0 ≤ t - (1 - t) * ouRetainedScale c)
    (hgap : 0 ≤ globalContractedRadialGap c t Q δ)
    (hmargin : radiusSquared x0 ≤ Q - δ) :
    outsidePosteriorDenominatorReal κ α c t
        (ouContractedInterpolation κ c t x0) ≤
      posteriorKernelReal c t
        (globalContractedRadialGap c t Q δ ^ 2) := by
  have hENN := outsidePosteriorDenominator_le_global_separation
    hQdef hQδ hδ hc hc1 ht0 ht1 hcoef hgap hmargin
  have htop : separatedKernelUpperBound c t
      (globalContractedRadialGap c t Q δ ^ 2) ≠ (⊤ : ENNReal) := by
    unfold separatedKernelUpperBound
    exact ENNReal.ofReal_ne_top
  have hreal := ENNReal.toReal_mono htop hENN
  change (outsidePosteriorDenominator κ α c t
      (ouContractedInterpolation κ c t x0)).toReal ≤
    posteriorKernelReal c t
      (globalContractedRadialGap c t Q δ ^ 2)
  simpa [separatedKernelUpperBound,
    ENNReal.toReal_ofReal (posteriorKernelReal_pos hc ht1).le] using hreal

/-- The variable separated Gaussian profile vanishes as terminal time is
approached from below.  The proof first freezes half of the positive terminal
gap and then applies the exact off-diagonal Gaussian estimate. -/
theorem globalGapKernel_tendsto_zero
    (c : ℝ) {Q δ : ℝ} (hc : 0 < c)
    (hQδ : 0 ≤ Q - δ) (hδ : 0 < δ) :
    Tendsto
      (fun ε : ℝ => posteriorKernelReal c (1 - ε)
        (globalContractedRadialGap c (1 - ε) Q δ ^ 2))
      (nhdsWithin (0 : ℝ) (Ioi 0)) (𝓝 0) := by
  let L := Real.sqrt Q - Real.sqrt (Q - δ)
  let q := (L / 2) ^ 2
  have hL : 0 < L := by
    exact terminalRadialGap_pos hQδ hδ
  have hq : 0 < q := by
    dsimp [q]
    positivity
  have hgap_tendsto : Tendsto
      (fun ε : ℝ => globalContractedRadialGap c (1 - ε) Q δ)
      (nhdsWithin (0 : ℝ) (Ioi 0)) (𝓝 L) := by
    have hcontinuous : ContinuousAt
        (fun ε : ℝ => globalContractedRadialGap c (1 - ε) Q δ) 0 := by
      unfold globalContractedRadialGap
      fun_prop
    simpa [L] using hcontinuous.continuousWithinAt.tendsto
  have heventGap : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0),
      L / 2 < globalContractedRadialGap c (1 - ε) Q δ :=
    hgap_tendsto.eventually (Ioi_mem_nhds (by linarith : L / 2 < L))
  have hfixed : Tendsto
      (fun ε : ℝ => posteriorKernelReal c (1 - ε) q)
      (nhdsWithin (0 : ℝ) (Ioi 0)) (𝓝 0) := by
    have hlittle := offDiagonalKernel_isLittleO_power_nhdsGT_zero hc hq 0
    have hone : Tendsto (fun _ : ℝ => (1 : ℝ))
        (nhdsWithin (0 : ℝ) (Ioi 0)) (𝓝 1) := tendsto_const_nhds
    simpa using hlittle.tendsto_zero_of_tendsto hone
  apply squeeze_zero'
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (posteriorKernelReal_pos hc (sub_lt_self 1 hε)).le
  · filter_upwards [self_mem_nhdsWithin, heventGap] with ε hε hgapε
    have hqgap : q ≤ globalContractedRadialGap c (1 - ε) Q δ ^ 2 := by
      dsimp [q]
      nlinarith
    exact posteriorKernelReal_anti hc (sub_lt_self 1 hε) hqgap
  · exact hfixed

/-- The complete outside denominator tends to zero at the contracted centre
of every strict-core interior point. -/
theorem outsidePosteriorDenominatorReal_tendsto_zero_at_contractedCentre
    {κ α c Q δ : ℝ} {x0 : ℝ × ℝ}
    (hQdef : Q = coreThreshold κ α)
    (hQδ : 0 ≤ Q - δ) (hδ : 0 < δ)
    (hc : 0 < c) (hc1 : c ≤ 1)
    (hmargin : radiusSquared x0 ≤ Q - δ) :
    Tendsto
      (fun ε : ℝ => outsidePosteriorDenominatorReal κ α c (1 - ε)
        (ouContractedInterpolation κ c (1 - ε) x0))
      (nhdsWithin (0 : ℝ) (Ioi 0)) (𝓝 0) := by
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
  have hgapEvent : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0),
      0 ≤ gapProfile ε :=
    (hgapContinuous.continuousWithinAt.tendsto.eventually
      (Ioi_mem_nhds hgap0)).mono fun _ h => h.le
  have hcoefEvent : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0),
      0 ≤ coefficient ε :=
    (hcoefContinuous.continuousWithinAt.tendsto.eventually
      (Ioi_mem_nhds hcoef0)).mono fun _ h => h.le
  have hepsilonLtOne : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0), ε < 1 :=
    Filter.Eventually.filter_mono inf_le_left
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  apply squeeze_zero'
  · exact Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg
  · filter_upwards [self_mem_nhdsWithin, hepsilonLtOne, hgapEvent, hcoefEvent]
      with ε hε hε1 hgapε hcoefε
    have hcoefActual :
        0 ≤ 1 - ε - (1 - (1 - ε)) * ouRetainedScale c := by
      simpa [coefficient] using hcoefε
    have hgapActual :
        0 ≤ globalContractedRadialGap c (1 - ε) Q δ := by
      simpa [gapProfile] using hgapε
    exact outsidePosteriorDenominatorReal_le_global_separation
      hQdef hQδ hδ hc hc1 (sub_nonneg.mpr hε1.le) (sub_lt_self 1 hε)
        hcoefActual hgapActual hmargin
  · exact globalGapKernel_tendsto_zero c hc hQδ hδ

end

end VPSP.RadialTwistGlobalOutsideDenominator

#print axioms VPSP.RadialTwistGlobalOutsideDenominator.outsidePosteriorDenominatorReal_le_global_separation
#print axioms VPSP.RadialTwistGlobalOutsideDenominator.globalGapKernel_tendsto_zero
#print axioms VPSP.RadialTwistGlobalOutsideDenominator.outsidePosteriorDenominatorReal_tendsto_zero_at_contractedCentre
