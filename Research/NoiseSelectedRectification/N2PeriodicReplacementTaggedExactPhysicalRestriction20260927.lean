import Research.NoiseSelectedRectification.N2PeriodicReplacementTaggedImageMeasure20260927
import Research.NoiseSelectedRectification.N2PeriodicMatchedRegionExactLikelihood20260927

/-! The matched replacement region differs from the explicit physical
allocation only by a null set for every genuine positive-noise posterior.
Thus decoding the owner-tagged raw chart image yields the full explicit
physical restriction as an equality of measures, not just equal total mass. -/

namespace VPSP.N2PeriodicReplacementTaggedExactPhysicalRestriction20260927

open Set MeasureTheory
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicP1Calibration
open VPSP.P2NSRSPeriodicGenericPosteriorBridge
open VPSP.P2NSRSPeriodicExplicitNonescape
open VPSP.N2PeriodicExplicitPlaneAtlasBridge20260927
open VPSP.N2PeriodicExplicitRarePosteriorRate20260927
open VPSP.N2PeriodicReplacementMatchedPosteriorCoverage20260927
open VPSP.N2PeriodicMatchedRegionExactLikelihood20260927
open VPSP.N2PeriodicReplacementTaggedImageMeasure20260927

noncomputable section

theorem matchedReplacementCOVRegion_subset_explicitPhysicalRegion :
    matchedReplacementCOVRegion ⊆ periodicNSRSExplicitPhysicalRegion := by
  rw [← periodicExplicitPlaneCell_union_eq_explicitPhysicalRegion]
  intro x hx
  rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
  exact Set.mem_iUnion.mpr ⟨i, hi.1⟩

/-- At each positive noise level, the matched COV region and explicit
physical allocation agree almost everywhere under the genuine posterior. -/
theorem matchedReplacementCOVRegion_ae_eq_explicitPhysicalRegion
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    matchedReplacementCOVRegion =ᵐ[explicitGaussianPosterior epsilon]
      periodicNSRSExplicitPhysicalRegion := by
  letI : IsProbabilityMeasure (explicitGaussianPosterior epsilon) := by
    exact residualPosteriorMeasure_periodic_isProbability hepsilon
  have hmass := matchedRegion_posteriorMass_eq_explicitPhysicalRegion hepsilon
  have hle : explicitGaussianPosterior epsilon periodicNSRSExplicitPhysicalRegion ≤
      explicitGaussianPosterior epsilon matchedReplacementCOVRegion := by
    exact (ENNReal.toReal_le_toReal
      (measure_ne_top _ _) (measure_ne_top _ _)).mp hmass.symm.le
  exact ae_eq_of_subset_of_measure_ge
    matchedReplacementCOVRegion_subset_explicitPhysicalRegion hle
    measurableSet_matchedReplacementCOVRegion.nullMeasurableSet
    (measure_ne_top _ _)

/-- Equality of posterior restrictions, stronger than equality of their
total event masses. -/
theorem posterior_restrict_matched_eq_explicitPhysicalRegion
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (explicitGaussianPosterior epsilon).restrict matchedReplacementCOVRegion =
      (explicitGaussianPosterior epsilon).restrict periodicNSRSExplicitPhysicalRegion :=
  Measure.restrict_congr_set
    (matchedReplacementCOVRegion_ae_eq_explicitPhysicalRegion hepsilon)

/-- The exact tagged-image decoder is the posterior restricted to the
original explicit physical allocation, at every positive noise level. -/
theorem replacementTaggedRawImage_decode_eq_explicitPhysicalRestriction
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    Measure.map replacementTaggedDecode (replacementTaggedRawImage epsilon) =
      (explicitGaussianPosterior epsilon).restrict periodicNSRSExplicitPhysicalRegion := by
  rw [replacementTaggedRawImage_decode_eq_restricted_posterior]
  exact posterior_restrict_matched_eq_explicitPhysicalRegion hepsilon

end
end VPSP.N2PeriodicReplacementTaggedExactPhysicalRestriction20260927

#print axioms VPSP.N2PeriodicReplacementTaggedExactPhysicalRestriction20260927.matchedReplacementCOVRegion_ae_eq_explicitPhysicalRegion
#print axioms VPSP.N2PeriodicReplacementTaggedExactPhysicalRestriction20260927.posterior_restrict_matched_eq_explicitPhysicalRegion
#print axioms VPSP.N2PeriodicReplacementTaggedExactPhysicalRestriction20260927.replacementTaggedRawImage_decode_eq_explicitPhysicalRestriction
