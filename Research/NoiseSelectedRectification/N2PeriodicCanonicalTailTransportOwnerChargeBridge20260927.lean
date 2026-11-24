import Research.NoiseSelectedRectification.N2PeriodicCanonicalTailTransportCertificate20260927
import Research.NoiseSelectedRectification.N2PeriodicCanonicalBallTailConsumer20260927

/-! A compositional certificate for the conditional periodic canonical regime.

The transport certificate and the matching-scale owner-charge estimate are
proved in separate modules.  This file records their exact conjunction on the
same literal least-grid canonical allocation: the nonescape hypothesis yields
the tail transport gate (hence a common sheet/root neighbourhood radius), and
simultaneously gives the rank-one vanishing of the selected likelihood tail.
No source equivariance or phase-band coverage is used here.
-/

namespace VPSP.N2PeriodicCanonicalTailTransportOwnerChargeBridge20260927

open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCanonicalPhysicalRegion
open Set MeasureTheory Filter
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.N2ActualSelectedTailPriorMass20260926
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.N2PeriodicCanonicalTailTransportCertificate20260927
open VPSP.N2PeriodicCanonicalBallTailConsumer20260927

noncomputable section

/-- Conditional bridge: one canonical nonescape certificate controls both the
geometric tail transport and the probabilistic rank-one tail.  The two
conclusions refer to the original canonical source/allocation, so this is a
safe middleware theorem between N2 geometry and N3 likelihood estimates. -/
theorem canonical_nonescape_transport_and_ownerCharge
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    {eta : ℝ} (heta : 0 < eta) :
    (∃ r : ℝ, 0 < r ∧
      (∀ s y : ℝ, |y| < r →
        pairToPlane (s, y) ∈ canonicalPhysicalRegion periodicNSRSSkeleton
          periodicNSRSSkeleton_hasCleanStratumCompatibility
          periodicNSRSSkeleton_hasLocalStratumOwnership) ∧
      (∀ n : ℤ, Metric.ball (pairToPlane
        (VPSP.P1PeriodicMixedCodimensionWitness.periodicIsolatedPoint n)) r ⊆
        canonicalPhysicalRegion periodicNSRSSkeleton
          periodicNSRSSkeleton_hasCleanStratumCompatibility
          periodicNSRSSkeleton_hasLocalStratumOwnership)) ∧
    (∃ N : ℕ, Filter.Eventually (fun epsilon : ℝ =>
      (∫ z in allocatedTail
          (nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
            periodicNSRSSkeleton_hasCleanStratumCompatibility
            periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne) N,
        residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
          N2PeriodicSheetCanonicalIncidenceCharge20260927.periodicStandardGaussianPrior) / epsilon < eta)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))) := by
  constructor
  · exact tail_transport_forces_uniform_sheet_and_isolated_root_neighborhoods
      (canonical_nonescape_iff_tail_low_residual_core_source_transport.mp
        hnonescape)
  · exact exists_eventual_periodic_selectedTail_via_ownerIncidence_div_epsilon_lt
      hnonescape hne heta

end
end VPSP.N2PeriodicCanonicalTailTransportOwnerChargeBridge20260927

#print axioms VPSP.N2PeriodicCanonicalTailTransportOwnerChargeBridge20260927.canonical_nonescape_transport_and_ownerCharge
