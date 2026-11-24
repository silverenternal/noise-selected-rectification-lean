import Research.NoiseSelectedRectification.N2PeriodicCanonicalActualEscapeLocalization20260927
import Research.NoiseSelectedRectification.N1PeriodicCanonicalIsolatedUniformBallNecessity20260927

/-! An exact tail-only certificate for the original periodic canonical region.
The compact source gap handles every bounded horizontal slab. Thus the
two-shift source question can be confined to one asymptotic tail, while every
statement still refers to the literal least-grid source union. -/

namespace VPSP.N2PeriodicCanonicalTailTransportCertificate20260927

open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.N2PeriodicCanonicalNonescapeProducer20260927
open VPSP.N2PeriodicFullCertificateEquivariance20260927
open VPSP.N2PeriodicCanonicalLowResidualTransportCriterion20260927
open VPSP.N2PeriodicCanonicalActualEscapeLocalization20260927
open VPSP.N1PeriodicCanonicalIsolatedUniformBallNecessity20260927

noncomputable section

/-- One residual threshold and one horizontal cutoff suffice for backward
transport from the compact core on the far tail. The source is the original
least reciprocal-grid canonical union. -/
def HasTailLowResidualCoreSourceTransport : Prop :=
  ∃ R δ : ℝ, 0 < δ ∧ ∀ (k : ℤ) (x : Plane),
    R < |(planeToPair x).1| →
    ‖periodicNSRSSkeleton.residual x‖ < δ →
    periodicPlaneTwoShift k x ∈ periodicFundamentalCompactCore →
    periodicPlaneTwoShift k x ∈
      canonicalPhysicalRegion periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership →
    x ∈ canonicalPhysicalRegion periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership

/-- A global low-residual transport threshold restricts to every tail. -/
theorem tail_transport_of_low_residual_core_source_transport
    (htransport : HasLowResidualCoreSourceTransport) :
    HasTailLowResidualCoreSourceTransport := by
  obtain ⟨δ, hδ, hback⟩ := htransport
  exact ⟨0, δ, hδ, fun k x _ hx hkcore hksource =>
    hback k x hx hkcore hksource⟩

/-- Compact-slab coverage and the actual escape-localization theorem turn
one tail certificate into the full low-residual transport gate. -/
theorem low_residual_core_source_transport_of_tail_transport
    (htail : HasTailLowResidualCoreSourceTransport) :
    HasLowResidualCoreSourceTransport := by
  by_contra hfail
  obtain ⟨R, δ, hδ, hback⟩ := htail
  obtain ⟨k, x, hxR, hxδ, hxcore, hxsource, hxoutside⟩ :=
    actual_source_transport_failure_escapes_every_horizontal_slab
      hfail R δ hδ
  exact hxoutside (hback k x hxR hxδ hxcore hxsource)

/-- Original canonical nonescape is equivalent to eventual backward
two-shift transport on a single low-residual horizontal tail. -/
theorem canonical_nonescape_iff_tail_low_residual_core_source_transport :
    HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership ↔
    HasTailLowResidualCoreSourceTransport := by
  rw [canonical_nonescape_iff_low_residual_core_source_transport]
  exact ⟨tail_transport_of_low_residual_core_source_transport,
    low_residual_core_source_transport_of_tail_transport⟩

/-- The tail transport certificate forces both known quantitative tests on
the same literal canonical union: a uniform sheet strip and one common ball
radius around every isolated integer-grid root. -/
theorem tail_transport_forces_uniform_sheet_and_isolated_root_neighborhoods
    (htail : HasTailLowResidualCoreSourceTransport) :
    ∃ r : ℝ, 0 < r ∧
      (∀ s y : ℝ, |y| < r →
        pairToPlane (s, y) ∈ canonicalPhysicalRegion periodicNSRSSkeleton
          periodicNSRSSkeleton_hasCleanStratumCompatibility
          periodicNSRSSkeleton_hasLocalStratumOwnership) ∧
      (∀ n : ℤ, Metric.ball (pairToPlane
        (VPSP.P1PeriodicMixedCodimensionWitness.periodicIsolatedPoint n)) r ⊆
        canonicalPhysicalRegion periodicNSRSSkeleton
          periodicNSRSSkeleton_hasCleanStratumCompatibility
          periodicNSRSSkeleton_hasLocalStratumOwnership) := by
  exact canonical_nonescape_forces_uniform_sheet_and_root_neighborhoods
    (canonical_nonescape_iff_tail_low_residual_core_source_transport.mpr htail)

/-- Failure is witnessed beyond every horizontal cutoff and below every
positive threshold, with the translate in the actual core source union. -/
theorem not_tail_transport_iff_arbitrarily_far_actual_source_escape :
    ¬ HasTailLowResidualCoreSourceTransport ↔
    ∀ (R δ : ℝ), 0 < δ → ∃ (k : ℤ) (x : Plane),
      R < |(planeToPair x).1| ∧
      ‖periodicNSRSSkeleton.residual x‖ < δ ∧
      periodicPlaneTwoShift k x ∈ periodicFundamentalCompactCore ∧
      periodicPlaneTwoShift k x ∈
        canonicalPhysicalRegion periodicNSRSSkeleton
          periodicNSRSSkeleton_hasCleanStratumCompatibility
          periodicNSRSSkeleton_hasLocalStratumOwnership ∧
      x ∉ canonicalPhysicalRegion periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership := by
  constructor
  · intro hfail R δ hδ
    apply actual_source_transport_failure_escapes_every_horizontal_slab
      (fun h => hfail (tail_transport_of_low_residual_core_source_transport h))
      R δ hδ
  · intro hescape htail
    obtain ⟨R, δ, hδ, hback⟩ := htail
    obtain ⟨k, x, hxR, hxδ, hxcore, hxsource, hxoutside⟩ :=
      hescape R δ hδ
    exact hxoutside (hback k x hxR hxδ hxcore hxsource)

end
end VPSP.N2PeriodicCanonicalTailTransportCertificate20260927

#print axioms VPSP.N2PeriodicCanonicalTailTransportCertificate20260927.canonical_nonescape_iff_tail_low_residual_core_source_transport
#print axioms VPSP.N2PeriodicCanonicalTailTransportCertificate20260927.tail_transport_forces_uniform_sheet_and_isolated_root_neighborhoods
#print axioms VPSP.N2PeriodicCanonicalTailTransportCertificate20260927.not_tail_transport_iff_arbitrarily_far_actual_source_escape
