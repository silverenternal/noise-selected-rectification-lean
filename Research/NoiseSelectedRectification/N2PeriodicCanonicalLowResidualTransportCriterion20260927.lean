import Research.NoiseSelectedRectification.N2PeriodicCanonicalNonescapeSymmetryGate20260927

/-! The source transport needed for periodic nonescape is only transport of
points with sufficiently small residual whose translate lies in the compact
fundamental core. This is weaker than invariance of the whole canonical
region and keeps the actual least-grid source union in the statement. -/

namespace VPSP.N2PeriodicCanonicalLowResidualTransportCriterion20260927

open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.N2PeriodicCanonicalNonescapeProducer20260927
open VPSP.N2PeriodicFullCertificateEquivariance20260927
open VPSP.N2PeriodicCanonicalNonescapeSymmetryGate20260927

noncomputable section

/-- The exact restricted backward-transport gate. The shifted point is in
the compact core and in the actual canonical region. -/
def HasLowResidualCoreSourceTransport : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ (k : ℤ) (x : Plane),
    ‖periodicNSRSSkeleton.residual x‖ < δ →
    periodicPlaneTwoShift k x ∈ periodicFundamentalCompactCore →
    periodicPlaneTwoShift k x ∈
      canonicalPhysicalRegion periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership →
    x ∈ canonicalPhysicalRegion periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership

/-- Only the restricted gate is needed to globalize the checked compact
residual gap. Full source equivariance is an unnecessarily strong premise. -/
theorem canonical_nonescape_of_low_residual_core_source_transport
    (htransport : HasLowResidualCoreSourceTransport) :
    HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership := by
  obtain ⟨δ, hδ, hback⟩ := htransport
  obtain ⟨ε, hε, hgap⟩ := periodic_compact_core_canonical_gap
    periodicFundamentalCompactCore isCompact_periodicFundamentalCompactCore
  refine ⟨min δ (min ε (1 / 8)), by positivity, ?_⟩
  intro x hx
  have hxδ : ‖periodicNSRSSkeleton.residual x‖ < δ :=
    lt_of_lt_of_le hx (min_le_left _ _)
  have hxε : ‖periodicNSRSSkeleton.residual x‖ < ε :=
    lt_of_lt_of_le hx ((min_le_right _ _).trans (min_le_left _ _))
  have hxsmall : ‖periodicNSRSSkeleton.residual x‖ < 1 / 8 :=
    lt_of_lt_of_le hx ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨k, hkcore⟩ := small_residual_two_shift_mem_compact_core x hxsmall
  apply hback k x hxδ hkcore
  apply hgap (periodicPlaneTwoShift k x) hkcore
  simpa only [periodicNSRSSkeleton_residual_two_shift] using hxε

/-- Nonescape itself supplies restricted backward transport, so this gate
characterizes the exact remaining global condition after compactness. -/
theorem canonical_nonescape_iff_low_residual_core_source_transport :
    HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership ↔
    HasLowResidualCoreSourceTransport := by
  constructor
  · rintro ⟨δ, hδ, hcover⟩
    refine ⟨δ, hδ, ?_⟩
    intro k x hx _ _
    exact hcover x hx
  · exact canonical_nonescape_of_low_residual_core_source_transport

/-- Failure of literal nonescape produces arbitrarily low-residual escape
points. Each has a two-shift translate inside the compact core and inside
the actual canonical source union; the failure is exactly backward source
transport, not a failure of the compact F-side gap. -/
theorem arbitrarily_small_escape_has_canonical_compact_translate
    (hfail : ¬ HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership) :
    ∀ δ : ℝ, 0 < δ → ∃ (k : ℤ) (x : Plane),
      ‖periodicNSRSSkeleton.residual x‖ < δ ∧
      periodicPlaneTwoShift k x ∈ periodicFundamentalCompactCore ∧
      periodicPlaneTwoShift k x ∈
        canonicalPhysicalRegion periodicNSRSSkeleton
          periodicNSRSSkeleton_hasCleanStratumCompatibility
          periodicNSRSSkeleton_hasLocalStratumOwnership ∧
      x ∉ canonicalPhysicalRegion periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership := by
  classical
  have hnot : ¬ HasLowResidualCoreSourceTransport :=
    (not_iff_not.mpr canonical_nonescape_iff_low_residual_core_source_transport).mp hfail
  unfold HasLowResidualCoreSourceTransport at hnot
  push Not at hnot
  intro δ hδ
  exact hnot δ hδ

end
end VPSP.N2PeriodicCanonicalLowResidualTransportCriterion20260927

#print axioms VPSP.N2PeriodicCanonicalLowResidualTransportCriterion20260927.canonical_nonescape_of_low_residual_core_source_transport
#print axioms VPSP.N2PeriodicCanonicalLowResidualTransportCriterion20260927.canonical_nonescape_iff_low_residual_core_source_transport
#print axioms VPSP.N2PeriodicCanonicalLowResidualTransportCriterion20260927.arbitrarily_small_escape_has_canonical_compact_translate
