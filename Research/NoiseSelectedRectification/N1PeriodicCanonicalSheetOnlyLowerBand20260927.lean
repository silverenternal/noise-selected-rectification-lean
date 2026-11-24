import Research.NoiseSelectedRectification.N1PeriodicCanonicalSheetStripNecessity20260927
import Research.NoiseSelectedRectification.N2PeriodicCanonicalBallProjection20260927

/-! The actual least-grid isolated sources have radius at most one half.
Below height one half, only original sheet-centered sources can contribute to
the canonical physical union. -/

namespace VPSP.N1PeriodicCanonicalSheetOnlyLowerBand20260927

open Set
open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.P2NSRSCanonicalGridCOV
open VPSP.P2NSRSLocalCOVCell
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.N2PeriodicCanonicalBallProjection20260927
open VPSP.N1PeriodicCanonicalSheetStripNecessity20260927
open VPSP.N2PeriodicCanonicalNonescapeProducer20260927

noncomputable section

/-- Only the original least-grid source balls centered on the literal zero
sheet. This is a subunion of the original canonical region. -/
def periodicCanonicalSheetSourceUnion : Set Plane :=
  ⋃ x : periodicNSRSSkeleton.stratum (Sum.inl ()),
    reciprocalGridCanonicalOwnedCOVCellSource periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership (Sum.inl ()) x

/-- A point below height one half cannot lie in any actual isolated-root
least-grid source ball. The radius bound is derived from injectivity failure
of the real periodic forward map on the unit ball. -/
theorem not_mem_isolated_canonical_source_below_half
    (k : ℤ) (x : periodicNSRSSkeleton.stratum (Sum.inr k))
    (z : Plane) (hz : (planeToPair z).2 < 1 / 2) :
    z ∉ reciprocalGridCanonicalOwnedCOVCellSource periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership (Sum.inr k) x := by
  intro hmem
  have hx : (x : Plane) = pairToPlane (periodicIsolatedPoint k) := x.property
  have hr := periodic_isolated_canonical_radius_le_half k x
  have hdist : dist z (x : Plane) < 1 / 2 := by
    exact lt_of_lt_of_le (by simpa [reciprocalGridCanonicalOwnedCOVCellSource,
      localCOVCellSource] using hmem : dist z (x : Plane) <
        1 / ((reciprocalGridCanonicalOwnedCOVCellIndex periodicNSRSSkeleton
          periodicNSRSSkeleton_hasCleanStratumCompatibility
          periodicNSRSSkeleton_hasLocalStratumOwnership (Sum.inr k) x : ℝ) + 1)) hr
  have hcoord := abs_planeToPair_snd_le_norm (z - (x : Plane))
  have hsub : (planeToPair (z - (x : Plane))).2 = (planeToPair z).2 - 1 := by
    rw [← planeToPairLinear_apply, map_sub, planeToPairLinear_apply,
      planeToPairLinear_apply, hx, planeToPair_pairToPlane]
    rfl
  rw [hsub] at hcoord
  have hbound : |(planeToPair z).2 - 1| < 1 / 2 := by
    exact lt_of_le_of_lt hcoord (by simpa [dist_eq_norm] using hdist)
  have habs := (abs_lt.mp hbound).1
  linarith

/-- On the entire lower height band, the full original canonical union
equals its sheet-centered subunion. This makes the sheet branch of the
nonescape obstruction literal rather than an informal allocation split. -/
theorem canonical_region_iff_sheet_sources_below_half
    (z : Plane) (hz : (planeToPair z).2 < 1 / 2) :
    z ∈ canonicalPhysicalRegion periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership ↔
      z ∈ periodicCanonicalSheetSourceUnion := by
  constructor
  · intro hmem
    rcases Set.mem_iUnion.mp hmem with ⟨a, ha⟩
    cases a with
    | inl u =>
        cases u
        exact ha
    | inr k =>
        rcases Set.mem_iUnion.mp ha with ⟨x, hx⟩
        exact False.elim (not_mem_isolated_canonical_source_below_half k x z hz hx)
  · intro hmem
    exact Set.mem_iUnion.mpr ⟨Sum.inl (), hmem⟩

/-- Canonical nonescape would force a uniform *sheet-source-only* strip.
Isolated centers cannot repair any missing lower-sheet coverage. -/
theorem canonical_nonescape_forces_sheet_only_lower_strip
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership) :
    ∃ r : ℝ, 0 < r ∧ ∀ s y : ℝ, |y| < r →
      pairToPlane (s, y) ∈ periodicCanonicalSheetSourceUnion := by
  obtain ⟨r, hr, hstrip⟩ := canonical_nonescape_forces_uniform_sheet_strip hnonescape
  refine ⟨min r (1 / 4), by positivity, ?_⟩
  intro s y hy
  apply (canonical_region_iff_sheet_sources_below_half _ ?_).mp
  · exact hstrip s y (lt_of_lt_of_le hy (min_le_left _ _))
  · have hupper : y ≤ |y| := le_abs_self y
    have hquarter : |y| < (1 / 4 : ℝ) := lt_of_lt_of_le hy (min_le_right _ _)
    simpa only [planeToPair_pairToPlane] using (show y < (1 / 2 : ℝ) by linarith)

/-- A real positive source-only strip is already available on one compact
fundamental interval. Its width comes from the actual selected source union;
globalizing it requires a source-union translation theorem. -/
theorem exists_fundamental_sheet_only_strip :
    ∃ r : ℝ, 0 < r ∧ ∀ s y : ℝ,
      s ∈ Set.Icc (0 : ℝ) 2 → |y| < r →
      pairToPlane (s, y) ∈ periodicCanonicalSheetSourceUnion := by
  obtain ⟨δ, hδ, hgap⟩ := periodic_compact_core_canonical_gap
    periodicFundamentalCompactCore isCompact_periodicFundamentalCompactCore
  refine ⟨min (1 / 4) (δ / 2), by positivity, ?_⟩
  intro s y hs hy
  have hquarter : |y| < (1 / 4 : ℝ) := lt_of_lt_of_le hy (min_le_left _ _)
  have hδstrip : |y| < δ / 2 := lt_of_lt_of_le hy (min_le_right _ _)
  have hcore : pairToPlane (s, y) ∈ periodicFundamentalCompactCore := by
    unfold periodicFundamentalCompactCore
    refine ⟨(s, y), ⟨hs, ?_⟩, rfl⟩
    exact Set.mem_Icc.mpr (by constructor <;> linarith [(abs_lt.mp hquarter).1,
      (abs_lt.mp hquarter).2])
  have hres : ‖periodicNSRSSkeleton.residual (pairToPlane (s, y))‖ < δ :=
    periodicNSRS_sheetStrip_small_residual s y δ hy
  have hregion := hgap (pairToPlane (s, y)) hcore hres
  apply (canonical_region_iff_sheet_sources_below_half _ ?_).mp hregion
  simpa only [planeToPair_pairToPlane] using
    (show y < (1 / 2 : ℝ) by linarith [le_abs_self y])

end
end VPSP.N1PeriodicCanonicalSheetOnlyLowerBand20260927

#print axioms VPSP.N1PeriodicCanonicalSheetOnlyLowerBand20260927.not_mem_isolated_canonical_source_below_half
#print axioms VPSP.N1PeriodicCanonicalSheetOnlyLowerBand20260927.canonical_region_iff_sheet_sources_below_half
#print axioms VPSP.N1PeriodicCanonicalSheetOnlyLowerBand20260927.canonical_nonescape_forces_sheet_only_lower_strip
#print axioms VPSP.N1PeriodicCanonicalSheetOnlyLowerBand20260927.exists_fundamental_sheet_only_strip
