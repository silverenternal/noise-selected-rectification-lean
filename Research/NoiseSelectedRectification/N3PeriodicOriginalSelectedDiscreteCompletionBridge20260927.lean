import Research.NoiseSelectedRectification.N3PeriodicOriginalSelectedCemeteryObservable20260927

/-! A scalar completion bridge for the literal original isolated posterior.
The root-label ℓ¹ error and the exact cemetery mass are combined on the
(discrete root labels plus one cemetery label) state space.  This is only a
discrete observable statement; it makes no ambient physical-TV claim and does
not replace the canonical selected cells by an alternative atlas. -/
namespace VPSP.N3PeriodicOriginalSelectedDiscreteCompletionBridge20260927

open Filter Topology MeasureTheory Set
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSGaussianDensityPrior
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.N2PeriodicExplicitIsolatedAggregateSecondOrder20260927
open VPSP.N3PeriodicOriginalSelectedRootLabelL1_20260927
open VPSP.N3PeriodicOriginalSelectedCemeteryObservable20260927

noncomputable section

def originalSelectedDiscreteCompletionDefect
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (epsilon : ℝ) : ℝ :=
  (∑' i : ℕ,
      |originalSelectedRootConditionalPosteriorWeight hnonescape hne epsilon i -
        isolatedSecondOrderCoefficient i /
          isolatedSecondOrderTotalCoefficient|) +
    originalSelectedIsolatedOffTubeScaled hnonescape hne epsilon /
      originalSelectedIsolatedScaledTotal hnonescape hne epsilon

/-- The literal root-label law, completed by its exact cemetery label, has
vanishing scalar defect against the explicit isolated coefficient law. -/
theorem originalSelectedDiscreteCompletionDefect_tendsto_zero
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) :
    Tendsto (originalSelectedDiscreteCompletionDefect hnonescape hne)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hroot := originalSelectedRootConditionalPosteriorWeight_l1_tendsto
    hnonescape hne
  have hcem := originalSelectedIsolatedCemeteryMass_tendsto_zero
    hnonescape hne
  change Tendsto (fun epsilon : ℝ =>
      (∑' i : ℕ,
        |originalSelectedRootConditionalPosteriorWeight hnonescape hne epsilon i -
          isolatedSecondOrderCoefficient i /
            isolatedSecondOrderTotalCoefficient|) +
      originalSelectedIsolatedOffTubeScaled hnonescape hne epsilon /
        originalSelectedIsolatedScaledTotal hnonescape hne epsilon)
    (𝓝[>] (0 : ℝ)) (𝓝 0)
  simpa using hroot.add hcem

#print axioms originalSelectedDiscreteCompletionDefect_tendsto_zero

end
end VPSP.N3PeriodicOriginalSelectedDiscreteCompletionBridge20260927
