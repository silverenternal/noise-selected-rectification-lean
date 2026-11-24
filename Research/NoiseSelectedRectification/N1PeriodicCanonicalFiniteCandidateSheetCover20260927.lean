import Research.NoiseSelectedRectification.N1PeriodicCanonicalSheetOnlyLowerBand20260927

/-! A compact fundamental sheet strip is covered by finitely many actual
least-grid source balls. The finiteness is derived from the original source
union, not supplied as an atlas. -/

namespace VPSP.N1PeriodicCanonicalFiniteCandidateSheetCover20260927

open Set
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCanonicalGridCOV
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.N1PeriodicCanonicalSheetOnlyLowerBand20260927

noncomputable section

/-- A closed physical fundamental strip. -/
def periodicFundamentalSheetCore (r : ℝ) : Set Plane :=
  pairToPlane '' (Set.Icc (0 : ℝ) 2 ×ˢ Set.Icc (-r) r)

theorem isCompact_periodicFundamentalSheetCore (r : ℝ) :
    IsCompact (periodicFundamentalSheetCore r) := by
  exact (isCompact_Icc.prod isCompact_Icc).image contDiff_pairToPlane.continuous

/-- A finite subfamily of the *actual least-grid sheet sources* covers a
closed fundamental strip of positive thickness. The centers and their
selected radii are those already present in the canonical union. -/
theorem exists_finite_actual_sheet_source_cover_fundamental_core :
    ∃ r : ℝ, 0 < r ∧
      ∃ head : Finset (periodicNSRSSkeleton.stratum (Sum.inl ())),
        periodicFundamentalSheetCore r ⊆
          ⋃ x ∈ head,
            reciprocalGridCanonicalOwnedCOVCellSource periodicNSRSSkeleton
              periodicNSRSSkeleton_hasCleanStratumCompatibility
              periodicNSRSSkeleton_hasLocalStratumOwnership (Sum.inl ()) x := by
  obtain ⟨R, hR, hcover⟩ := exists_fundamental_sheet_only_strip
  let r := R / 2
  have hr : 0 < r := by dsimp [r]; positivity
  let U : periodicNSRSSkeleton.stratum (Sum.inl ()) → Set Plane :=
    fun x => reciprocalGridCanonicalOwnedCOVCellSource periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership (Sum.inl ()) x
  have hcompact : IsCompact (periodicFundamentalSheetCore r) :=
    isCompact_periodicFundamentalSheetCore r
  have hopen : ∀ x, IsOpen (U x) := by
    intro x
    exact reciprocalGridCanonicalOwnedCOVCellSource_isOpen
      periodicNSRSSkeleton periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership (Sum.inl ()) x
  have hsub : periodicFundamentalSheetCore r ⊆ ⋃ x, U x := by
    intro z hz
    rcases hz with ⟨⟨s, y⟩, ⟨hs, hy⟩, rfl⟩
    have habs : |y| ≤ r := abs_le.mpr hy
    have hless : |y| < R := by
      dsimp [r] at habs
      linarith
    exact hcover s y hs hless
  obtain ⟨head, hhead⟩ := hcompact.elim_finite_subcover U hopen hsub
  exact ⟨r, hr, head, hhead⟩

end
end VPSP.N1PeriodicCanonicalFiniteCandidateSheetCover20260927

#print axioms VPSP.N1PeriodicCanonicalFiniteCandidateSheetCover20260927.isCompact_periodicFundamentalSheetCore
#print axioms VPSP.N1PeriodicCanonicalFiniteCandidateSheetCover20260927.exists_finite_actual_sheet_source_cover_fundamental_core
