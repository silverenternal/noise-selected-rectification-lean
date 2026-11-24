import Research.NoiseSelectedRectification.N2PeriodicCanonicalLowResidualTransportCriterion20260927

/-! A failure of low-residual transport for the literal least-grid source
cannot be confined to any bounded physical set. This uses the actual source
union and its compact residual gap, rather than an abstract selected-source
countermodel. It is conditional: it does not assert such a failure exists. -/

namespace VPSP.N2PeriodicCanonicalActualEscapeLocalization20260927

open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.N2PeriodicCanonicalNonescapeProducer20260927
open VPSP.N2PeriodicFullCertificateEquivariance20260927
open VPSP.N2PeriodicCanonicalLowResidualTransportCriterion20260927

noncomputable section

/-- If the exact low-residual transport gate fails, an actual source escape
occurs beyond every prescribed physical radius, at arbitrarily small
residual. Its two-shift translate belongs to both the compact core and the
literal canonical region. -/
theorem actual_source_transport_failure_escapes_every_closed_ball
    (hfail : ¬ HasLowResidualCoreSourceTransport)
    (R ε : ℝ) (hε : 0 < ε) :
    ∃ (k : ℤ) (x : Plane),
      R < ‖x‖ ∧
      ‖periodicNSRSSkeleton.residual x‖ < ε ∧
      periodicPlaneTwoShift k x ∈ periodicFundamentalCompactCore ∧
      periodicPlaneTwoShift k x ∈
        canonicalPhysicalRegion periodicNSRSSkeleton
          periodicNSRSSkeleton_hasCleanStratumCompatibility
          periodicNSRSSkeleton_hasLocalStratumOwnership ∧
      x ∉ canonicalPhysicalRegion periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership := by
  classical
  obtain ⟨δ, hδ, hgap⟩ := periodic_compact_core_canonical_gap
    (Metric.closedBall (0 : Plane) R) (isCompact_closedBall (0 : Plane) R)
  have hnonescape : ¬ HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership := by
    intro h
    exact hfail (canonical_nonescape_iff_low_residual_core_source_transport.mp h)
  obtain ⟨k, x, hxsmall, hxcore, hxsource, hxoutside⟩ :=
    arbitrarily_small_escape_has_canonical_compact_translate hnonescape
      (min δ ε) (lt_min hδ hε)
  refine ⟨k, x, ?_, lt_of_lt_of_le hxsmall (min_le_right _ _),
    hxcore, hxsource, hxoutside⟩
  by_contra hbound
  have hxR : x ∈ Metric.closedBall (0 : Plane) R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using (le_of_not_gt hbound)
  exact hxoutside (hgap x hxR (lt_of_lt_of_le hxsmall (min_le_left _ _)))

/-- The escape in the literal source must run along the noncompact sheet
direction. Small residual already bounds the vertical coordinate, so a
horizontal slab also has a compact residual gap. -/
theorem actual_source_transport_failure_escapes_every_horizontal_slab
    (hfail : ¬ HasLowResidualCoreSourceTransport)
    (R ε : ℝ) (hε : 0 < ε) :
    ∃ (k : ℤ) (x : Plane),
      R < |(planeToPair x).1| ∧
      ‖periodicNSRSSkeleton.residual x‖ < ε ∧
      periodicPlaneTwoShift k x ∈ periodicFundamentalCompactCore ∧
      periodicPlaneTwoShift k x ∈
        canonicalPhysicalRegion periodicNSRSSkeleton
          periodicNSRSSkeleton_hasCleanStratumCompatibility
          periodicNSRSSkeleton_hasLocalStratumOwnership ∧
      x ∉ canonicalPhysicalRegion periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership := by
  classical
  let K : Set Plane :=
    pairToPlane '' ((Set.Icc (-R) R) ×ˢ (Set.Icc (-1 / 4 : ℝ) (5 / 4)))
  have hK : IsCompact K :=
    (isCompact_Icc.prod isCompact_Icc).image contDiff_pairToPlane.continuous
  obtain ⟨δ, hδ, hgap⟩ := periodic_compact_core_canonical_gap K hK
  have hnonescape : ¬ HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership := by
    intro h
    exact hfail (canonical_nonescape_iff_low_residual_core_source_transport.mp h)
  obtain ⟨k, x, hxsmall, hxcore, hxsource, hxoutside⟩ :=
    arbitrarily_small_escape_has_canonical_compact_translate hnonescape
      (min δ (min ε (1 / 8)))
      (lt_min hδ (lt_min hε (by norm_num)))
  have hxδ : ‖periodicNSRSSkeleton.residual x‖ < δ :=
    lt_of_lt_of_le hxsmall (min_le_left _ _)
  have hxε : ‖periodicNSRSSkeleton.residual x‖ < ε :=
    lt_of_lt_of_le hxsmall ((min_le_right _ _).trans (min_le_left _ _))
  have hxsmall' : ‖periodicNSRSSkeleton.residual x‖ < 1 / 8 :=
    lt_of_lt_of_le hxsmall ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨k, x, ?_, hxε, hxcore, hxsource, hxoutside⟩
  by_contra hbound
  have hs : |(planeToPair x).1| ≤ R := le_of_not_gt hbound
  have hyband := periodicNSRSSkeleton_small_residual_forces_vertical_bands x hxsmall'
  have hy : -(1 / 4 : ℝ) ≤ (planeToPair x).2 ∧
      (planeToPair x).2 ≤ 5 / 4 := by
    rcases hyband with h | h
    · have hh := abs_lt.mp h
      constructor <;> linarith
    · have hh := abs_lt.mp h
      constructor <;> linarith
  have hxK : x ∈ K := by
    refine ⟨planeToPair x, ?_, ?_⟩
    · change (planeToPair x).1 ∈ Set.Icc (-R) R ∧
        (planeToPair x).2 ∈ Set.Icc (-1 / 4 : ℝ) (5 / 4)
      constructor
      · exact Set.mem_Icc.mpr (abs_le.mp hs)
      · exact Set.mem_Icc.mpr ⟨by linarith [hy.1], hy.2⟩
    · exact pairToPlane_planeToPair x
  exact hxoutside (hgap x hxK hxδ)

end
end VPSP.N2PeriodicCanonicalActualEscapeLocalization20260927

#print axioms VPSP.N2PeriodicCanonicalActualEscapeLocalization20260927.actual_source_transport_failure_escapes_every_closed_ball
#print axioms VPSP.N2PeriodicCanonicalActualEscapeLocalization20260927.actual_source_transport_failure_escapes_every_horizontal_slab
