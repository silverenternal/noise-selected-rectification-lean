import Research.NoiseSelectedRectification.N2PeriodicReplacementMatchedPosteriorCoverage20260927
import Research.NoiseSelectedRectification.N2PeriodicFullCanonicalOwnerIncidenceSplit20260927

/-! Countable same-owner reassembly of the deterministic matched replacement
region. The only omitted parts of the explicit physical allocation are
Gaussian-null sheet boundary lines. -/

namespace VPSP.N2PeriodicMatchedRegionExactLikelihood20260927

open Set MeasureTheory
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSGaussianDensityPrior
open VPSP.P2NSRSPeriodicGenericPosteriorBridge
open VPSP.P2NSRSPeriodicExplicitNonescape
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSPromotedComplementTail
open VPSP.P1PeriodicMixedCodimensionPhysicalAllocation
open VPSP.P1PeriodicMixedCodimensionGaussianTail
open VPSP.N2PeriodicExplicitPlaneAtlasBridge20260927
open VPSP.N2PeriodicFullCanonicalOwnerIncidenceSplit20260927
open VPSP.N2PeriodicDeterministicCOVOwnerCoverage20260927
open VPSP.N2PeriodicReplacementMatchedPosteriorCoverage20260927
open VPSP.N1PeriodicExplicitNonlinearSheetCOV20260927
open VPSP.N2PeriodicExplicitIsolatedCOV20260927
open VPSP.N2PeriodicExplicitRarePosteriorRate20260927

noncomputable section

private def matchedCell (i : ℕ) : Set Plane :=
  periodicExplicitPlaneCell 0 i ∩ periodicReplacementCOVSourceByOwner i

private theorem matchedCell_measurable (i : ℕ) : MeasurableSet (matchedCell i) := by
  unfold matchedCell
  apply (measurableSet_periodicExplicitPlaneCell 0 i).inter
  cases i with
  | zero =>
      exact nonlinearSheetSource_isOpen.measurableSet.preimage
        continuous_planeToPair.measurable
  | succ i =>
      exact isolatedCOVSource_isOpen.measurableSet.preimage
        continuous_planeToPair.measurable

private theorem matchedCell_pairwise_disjoint :
    Pairwise (Function.onFun Disjoint matchedCell) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hxi hxj
  exact Set.disjoint_left.mp
    (periodicExplicitPlaneCell_pairwise_disjoint 0 hij) hxi.1 hxj.1

theorem matchedCell_likelihood_eq_explicitCell (epsilon : ℝ) (i : ℕ) :
    (∫ z in matchedCell i,
      residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
        VPSP.P2NSRSPeriodicGenericPosteriorBridge.periodicStandardGaussianPrior) =
    ∫ z in periodicExplicitPlaneCell 0 i,
      residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
        VPSP.P2NSRSPeriodicGenericPosteriorBridge.periodicStandardGaussianPrior := by
  rw [periodic_gaussianPrior_setIntegral_eq_pairDensity _
        (matchedCell_measurable i) epsilon,
      periodic_gaussianPrior_setIntegral_eq_pairDensity _
        (measurableSet_periodicExplicitPlaneCell 0 i) epsilon]
  congr 1
  simpa [matchedCell, matchedReplacementPairCell, periodicExplicitPlaneCell,
    preimage_inter, preimage_preimage, planeToPair_pairToPlane] using
    matchedReplacementPairCell_integral_eq_explicit_cell i
      (periodicPosteriorDensity epsilon)

theorem matchedRegion_likelihood_eq_explicitPhysicalRegion
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (∫ z in matchedReplacementCOVRegion,
      residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
        VPSP.P2NSRSPeriodicGenericPosteriorBridge.periodicStandardGaussianPrior) =
    ∫ z in VPSP.P2NSRSPeriodicExplicitNonescape.periodicNSRSExplicitPhysicalRegion,
      residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
        VPSP.P2NSRSPeriodicGenericPosteriorBridge.periodicStandardGaussianPrior := by
  let f := residualGaussianLikelihood periodicNSRSSkeleton epsilon
  let μ := VPSP.P2NSRSPeriodicGenericPosteriorBridge.periodicStandardGaussianPrior
  letI : IsProbabilityMeasure μ :=
    standardGaussianDensityPrior_isProbability periodicNSRSSkeleton
  have hf : Integrable f μ := by
    change Integrable
      (residualGaussianLikelihood periodicNSRSSkeleton epsilon) μ
    rw [residualGaussianLikelihood_eq_energyGapLikelihood]
    exact VPSP.P1EnergyGapPosteriorTail.integrable_energyGapLikelihood μ
      (measurable_residualEnergy periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility)
      (residualEnergy_nonneg periodicNSRSSkeleton) hepsilon
  have hmatched : (∫ z in matchedReplacementCOVRegion, f z ∂μ) =
      ∑' i, ∫ z in matchedCell i, f z ∂μ := by
    change (∫ z in ⋃ i, matchedCell i, f z ∂μ) = _
    exact integral_iUnion matchedCell_measurable matchedCell_pairwise_disjoint
      hf.integrableOn
  have hexp : (∫ z in
      VPSP.P2NSRSPeriodicExplicitNonescape.periodicNSRSExplicitPhysicalRegion, f z ∂μ) =
      ∑' i, ∫ z in periodicExplicitPlaneCell 0 i, f z ∂μ := by
    rw [← periodicExplicitPlaneCell_union_eq_explicitPhysicalRegion]
    exact integral_iUnion (measurableSet_periodicExplicitPlaneCell 0)
      (periodicExplicitPlaneCell_pairwise_disjoint 0) hf.integrableOn
  rw [hmatched, hexp]
  congr 1
  funext i
  exact matchedCell_likelihood_eq_explicitCell epsilon i

/-- At every positive noise level, the genuine full-evidence posterior gives
the matched COV-valid region exactly the same mass as the original explicit
sheet/isolated physical allocation. The difference is Gaussian-null, not
merely asymptotically negligible. -/
theorem matchedRegion_posteriorMass_eq_explicitPhysicalRegion
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (explicitGaussianPosterior epsilon matchedReplacementCOVRegion).toReal =
      (explicitGaussianPosterior epsilon
        VPSP.P2NSRSPeriodicExplicitNonescape.periodicNSRSExplicitPhysicalRegion).toReal := by
  rw [explicitGaussianPosterior_eventMass_eq_ratio hepsilon _
        measurableSet_matchedReplacementCOVRegion,
      explicitGaussianPosterior_eventMass_eq_ratio hepsilon _
        measurableSet_periodicNSRSExplicitPhysicalRegion,
      matchedRegion_likelihood_eq_explicitPhysicalRegion hepsilon]

end
end VPSP.N2PeriodicMatchedRegionExactLikelihood20260927

#print axioms VPSP.N2PeriodicMatchedRegionExactLikelihood20260927.matchedRegion_likelihood_eq_explicitPhysicalRegion
#print axioms VPSP.N2PeriodicMatchedRegionExactLikelihood20260927.matchedRegion_posteriorMass_eq_explicitPhysicalRegion
