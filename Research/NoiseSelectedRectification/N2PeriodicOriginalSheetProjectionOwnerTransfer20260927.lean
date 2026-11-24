import Research.NoiseSelectedRectification.N2PeriodicOriginalSelectedSheetGqPointwise20260927
import Research.NoiseSelectedRectification.N2PeriodicCanonicalBallProjection20260927

/-! Projection of an original sheet-labelled selected cell to the zero sheet
is assigned to an actual selected sheet owner, with index no later than the
source cell.  Disjointification need not preserve the numerical cell index. -/

namespace VPSP.N2PeriodicOriginalSheetProjectionOwnerTransfer20260927

open Set
open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.P2NSRSPeriodicP1Calibration
open VPSP.P2NSRSCountableOwnershipCover
open VPSP.N2PeriodicSelectedCompactCoreSourceTube20260927
open VPSP.N2PeriodicSheetCanonicalIncidenceCharge20260927
open VPSP.N2PeriodicCanonicalBallProjection20260927
open VPSP.N2CanonicalSelectedBoundaryOwner20260927
open VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924
open VPSP.N2SelectedCellGapGeometry20260926
open VPSP.N2PeriodicCanonicalSelectedGqDeterminantInterface20260927

noncomputable section

private theorem sheet_zero_cell_has_sheet_label
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (k : ℕ) (s : ℝ)
    (hcell : pairToPlane (s, 0) ∈ nearLevelCanonicalAllocatedCell
      periodicNSRSSkeleton periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne k) :
    nearLevelCanonicalAllocationLabel periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne k =
        Sum.inl () := by
  have htarget : periodicNSRSSkeleton.forward (pairToPlane (s, 0)) =
      periodicNSRSSkeleton.target := by
    change periodicPlaneForward (pairToPlane (s, 0)) = periodicPlaneTarget
    exact (periodicPlaneForward_eq_target_iff _).mpr
      (Or.inl (by simp [planeToPair_pairToPlane]))
  have hstratum := (forward_eq_target_iff_mem_stratum_of_mem_nearLevelCanonicalAllocatedCell
      periodicNSRSSkeleton periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne k hcell).mp htarget
  cases hlabel : nearLevelCanonicalAllocationLabel periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne k with
  | inl u => exact congrArg Sum.inl (Subsingleton.elim u ())
  | inr j =>
      rw [hlabel] at hstratum
      change pairToPlane (s, 0) ∈ periodicPlaneStratum (Sum.inr j) at hstratum
      have hpair := congrArg planeToPair hstratum
      have hy : (0 : ℝ) = 1 := by
        simpa [periodicPlaneStratum, periodicIsolatedPoint,
          planeToPair_pairToPlane] using congrArg Prod.snd hpair
      norm_num at hy

/-- The vertical projection of an actual original sheet-centred selected
cell lands in an actual sheet-labelled zero-slice cell whose owner occurs at
or before the original index. This is the exact owner transfer available
from the opaque Lindelöf enumeration. -/
theorem originalSelectedSheet_projection_has_earlier_sheet_owner
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ)
    (hcenter : (planeToPair ((nearLevelCanonicalAllocationIndex periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n).2 :
        NSRSAmbient 2)).2 = 0)
    {p : ℝ × ℝ}
    (hp : p ∈ disjointifyCover (periodicSelectedRawSource hnonescape hne) n) :
    ∃ k ≤ n,
      nearLevelCanonicalAllocationLabel periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne k =
          Sum.inl () ∧
      pairToPlane (p.2, 0) ∈ nearLevelCanonicalAllocatedCell
        periodicNSRSSkeleton periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne k := by
  have hqsource := periodic_sheetProjection_mem_rawSource hnonescape hne n
    hcenter hp.1
  by_cases hqcell : (0, p.2) ∈
      disjointifyCover (periodicSelectedRawSource hnonescape hne) n
  · have hphysical : pairToPlane (p.2, 0) ∈
        nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
          periodicNSRSSkeleton_hasCleanStratumCompatibility
          periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n := by
      rw [← periodic_sheetChart_disjointifiedRawSource_eq_selectedCell
        hnonescape hne n]
      simpa [affineSheetGlobalProductCoordinate,
        planeToPair_pairToPlane] using hqcell
    exact ⟨n, le_rfl,
      sheet_zero_cell_has_sheet_label hnonescape hne n p.2 hphysical,
      hphysical⟩
  · obtain ⟨k, hk, hkcell⟩ :=
      exists_earlier_disjointified_owner_of_source_not_cell
        (periodicSelectedRawSource hnonescape hne) n hqsource hqcell
    have hphysical : pairToPlane (p.2, 0) ∈
        nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
          periodicNSRSSkeleton_hasCleanStratumCompatibility
          periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne k := by
      rw [← periodic_sheetChart_disjointifiedRawSource_eq_selectedCell
        hnonescape hne k]
      simpa [affineSheetGlobalProductCoordinate,
        planeToPair_pairToPlane] using hkcell
    exact ⟨k, hk.le,
      sheet_zero_cell_has_sheet_label hnonescape hne k p.2 hphysical,
      hphysical⟩

/-- The owner-transfer statement applied to the actual inverse that occurs
in the pointwise physical `G_q` comparison. -/
theorem originalSelectedSheet_inverse_projection_has_earlier_sheet_owner
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) (s₀ : ℝ)
    (hcentre : (nearLevelCanonicalAllocationIndex periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n).2 =
        pairToPlane (s₀, 0))
    {w : Plane}
    (hw : w ∈ selectedCellChartImage periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n) :
    ∃ k ≤ n,
      nearLevelCanonicalAllocationLabel periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne k =
          Sum.inl () ∧
      pairToPlane ((planeToPair
        (periodicOriginalSelectedInverse hnonescape hne n w)).1, 0) ∈
        nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
          periodicNSRSSkeleton_hasCleanStratumCompatibility
          periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne k := by
  let z := periodicOriginalSelectedInverse hnonescape hne n w
  let p := affineSheetGlobalProductCoordinate z
  have hz : z ∈ nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n :=
    periodicOriginalSelectedInverse_mem_cell hnonescape hne n hw
  have hp : p ∈ disjointifyCover (periodicSelectedRawSource hnonescape hne) n := by
    rw [← periodic_sheetChart_disjointifiedRawSource_eq_selectedCell
      hnonescape hne n] at hz
    exact hz
  have hcenter : (planeToPair ((nearLevelCanonicalAllocationIndex periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n).2 :
        NSRSAmbient 2)).2 = 0 := by
    rw [hcentre, planeToPair_pairToPlane]
  simpa only [p, affineSheetGlobalProductCoordinate] using
    originalSelectedSheet_projection_has_earlier_sheet_owner
      hnonescape hne n hcenter hp

#print axioms originalSelectedSheet_projection_has_earlier_sheet_owner
#print axioms originalSelectedSheet_inverse_projection_has_earlier_sheet_owner

end
end VPSP.N2PeriodicOriginalSheetProjectionOwnerTransfer20260927
