import Research.NoiseSelectedRectification.N2PeriodicReplacementTaggedImageMeasure20260927
import Research.NoiseSelectedRectification.N2PeriodicMatchedRegionExactLikelihood20260927
import Research.NoiseSelectedRectification.P2ActualResidualProbabilityLaw

/-! Consequences for observables of the owner-tagged replacement chart law.
The decoder returns the physical point; the branch tag is kept in the source
measure even when different chart images overlap. -/

namespace VPSP.N2PeriodicReplacementTaggedDecodedLaw20260927

open Set Filter Topology MeasureTheory
open VPSP.P1StratifiedTaggedPosteriorLaw
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicP1Calibration
open VPSP.P2NSRSPeriodicGenericPosteriorBridge
open VPSP.P2NSRSPeriodicExplicitNonescape
open VPSP.P2ActualResidualProbabilityLaw
open VPSP.P2BoundedLipschitzWeakTopology
open VPSP.N2PeriodicReplacementTaggedImageMeasure20260927
open VPSP.N2PeriodicMatchedReplacementConditionalBL20260927
open VPSP.N2PeriodicMatchedRegionExactLikelihood20260927
open VPSP.N2PeriodicExplicitRarePosteriorRate20260927

noncomputable section

/-- Every positive-noise tagged raw chart image has exactly the genuine
posterior event mass of the explicit physical allocation. -/
theorem taggedRawImage_mass_eq_explicitPhysicalAllocation
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (replacementTaggedRawImage epsilon Set.univ).toReal =
      (explicitGaussianPosterior epsilon
        periodicNSRSExplicitPhysicalRegion).toReal := by
  rw [replacementTaggedRawImage_mass_eq_region]
  exact matchedRegion_posteriorMass_eq_explicitPhysicalRegion hepsilon

/-- The decoded tagged chart probability law has the physical unit-BL
limit, with no canonical nonescape assumption. -/
theorem decodedTaggedPosterior_boundedLipschitzConverges :
    BoundedLipschitzConverges
      (fun epsilon => Measure.map replacementTaggedDecode
        (replacementTaggedPosterior epsilon))
      periodicNSRSAmbientLimitMeasure := by
  simpa only [replacementTaggedPosterior_decode_eq_conditional] using
    matchedReplacementConditionalPosterior_boundedLipschitzConverges

/-- The same limit written as a test integral on the actual tagged
coordinate space. -/
theorem taggedPosterior_decode_unitBL_limit
    (test : Plane → ℝ) (htest : IsUnitBoundedLipschitz test) :
    Tendsto (fun epsilon : ℝ =>
      ∫ t, test (replacementTaggedDecode t) ∂replacementTaggedPosterior epsilon)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ x, test x ∂periodicNSRSAmbientLimitMeasure)) := by
  have h := matchedReplacementConditionalPosterior_boundedLipschitzConverges
    test htest
  apply h.congr'
  filter_upwards with epsilon
  exact (replacementTaggedPosterior_integral_decode epsilon test
    (htest.measurable.aestronglyMeasurable)).symm

/-- A probability-valued version of the decoded law. Away from the small
positive-noise regime where normalization is proved, use the ambient limit
law to give a total definition. -/
def decodedTaggedProbabilityLaw (epsilon : ℝ) : ProbabilityMeasure Plane :=
  by
    classical
    exact if h : IsProbabilityMeasure
        (Measure.map replacementTaggedDecode (replacementTaggedPosterior epsilon)) then
      ⟨Measure.map replacementTaggedDecode (replacementTaggedPosterior epsilon), h⟩
    else periodicResidualLimitLaw

theorem eventually_decodedTaggedProbabilityLaw_eq :
    ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      (decodedTaggedProbabilityLaw epsilon : Measure Plane) =
        Measure.map replacementTaggedDecode (replacementTaggedPosterior epsilon) := by
  filter_upwards [eventually_matchedReplacementConditionalPosterior_isProbability]
    with epsilon hprob
  have hmap : IsProbabilityMeasure
      (Measure.map replacementTaggedDecode (replacementTaggedPosterior epsilon)) := by
    simpa only [replacementTaggedPosterior_decode_eq_conditional] using hprob
  classical
  simp [decodedTaggedProbabilityLaw, hmap]

theorem decodedTaggedProbabilityLaw_tendsto :
    Tendsto decodedTaggedProbabilityLaw (𝓝[>] (0 : ℝ))
      (𝓝 periodicResidualLimitLaw) := by
  apply probabilityMeasure_tendsto_of_boundedLipschitzConverges
  intro test htest
  have h := decodedTaggedPosterior_boundedLipschitzConverges test htest
  apply h.congr'
  filter_upwards [eventually_decodedTaggedProbabilityLaw_eq]
    with epsilon heq
  rw [heq]

/-- Pullback of every bounded continuous physical observable has the
ambient limit under the genuine tagged coordinate law. -/
theorem taggedPosterior_decode_boundedContinuous_limit
    (test : BoundedContinuousFunction Plane ℝ) :
    Tendsto (fun epsilon : ℝ =>
      ∫ t, test (replacementTaggedDecode t) ∂replacementTaggedPosterior epsilon)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ x, test x ∂periodicNSRSAmbientLimitMeasure)) := by
  have hweak := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    decodedTaggedProbabilityLaw_tendsto) test
  have hmeas : ∀ epsilon : ℝ,
      AEStronglyMeasurable (fun x => test x)
        (matchedReplacementConditionalPosterior epsilon) :=
    fun _ => test.continuous.measurable.aestronglyMeasurable
  apply hweak.congr'
  filter_upwards [eventually_decodedTaggedProbabilityLaw_eq]
    with epsilon heq
  rw [heq, replacementTaggedPosterior_decode_eq_conditional]
  exact (replacementTaggedPosterior_integral_decode epsilon test (hmeas epsilon)).symm

end
end VPSP.N2PeriodicReplacementTaggedDecodedLaw20260927

#print axioms VPSP.N2PeriodicReplacementTaggedDecodedLaw20260927.taggedRawImage_mass_eq_explicitPhysicalAllocation
#print axioms VPSP.N2PeriodicReplacementTaggedDecodedLaw20260927.decodedTaggedPosterior_boundedLipschitzConverges
#print axioms VPSP.N2PeriodicReplacementTaggedDecodedLaw20260927.taggedPosterior_decode_unitBL_limit
#print axioms VPSP.N2PeriodicReplacementTaggedDecodedLaw20260927.decodedTaggedProbabilityLaw_tendsto
#print axioms VPSP.N2PeriodicReplacementTaggedDecodedLaw20260927.taggedPosterior_decode_boundedContinuous_limit
