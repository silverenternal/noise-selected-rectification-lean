import Research.NoiseSelectedRectification.N1PeriodicCanonicalRootWindowSourceSeparation20260927
import Research.NoiseSelectedRectification.N2PeriodicCanonicalZeroFibreTubeCriterion20260927
import Research.NoiseSelectedRectification.N1PeriodicChosenIFTSourceNonescapeObstruction20260927

/-! Canonical periodic nonescape is exactly a pair of quantitative source
conditions: a uniform original sheet-source strip and a uniform positive
least-grid radius at each isolated root. -/
namespace VPSP.N2PeriodicCanonicalTwoBranchNonescapeCriterion20260927

open Set Metric
open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCanonicalGridCOV
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.N1PeriodicCanonicalSheetOnlyLowerBand20260927
open VPSP.N1PeriodicCanonicalRootWindowSourceSeparation20260927
open VPSP.N2PeriodicIsolatedOriginalSourceUniformity20260927
open VPSP.N2PeriodicCanonicalZeroFibreTubeCriterion20260927
open VPSP.N1PeriodicChosenIFTSourceNonescapeObstruction20260927

noncomputable section

/-- A common sheet strip and common isolated-source radius cover one metric
tube around the literal full zero fibre. -/
theorem zeroFibre_tube_of_sheet_strip_and_isolated_grid_radius
    {rs ri : ℝ} (_hrs : 0 < rs) (_hri : 0 < ri)
    (hsheet : ∀ s y : ℝ, |y| < rs →
      pairToPlane (s, y) ∈ periodicCanonicalSheetSourceUnion)
    (hroot : ∀ n : ℤ, ri ≤ isolatedOriginalGridRadius n) :
    periodicZeroFibreTube (min rs ri) ⊆
      canonicalPhysicalRegion periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership := by
  intro x hx
  change x ∈ ⋃ z ∈ periodicNSRSSkeleton.zeroFibre,
    Metric.ball z (min rs ri) at hx
  obtain ⟨z, hz⟩ := Set.mem_iUnion.mp hx
  obtain ⟨hz0, hball⟩ := Set.mem_iUnion.mp hz
  have hdist : dist x z < min rs ri := Metric.mem_ball.mp hball
  rw [periodicNSRSSkeleton.zeroFibre_eq_iUnion] at hz0
  obtain ⟨alpha, halpha⟩ := Set.mem_iUnion.mp hz0
  cases alpha with
  | inl u =>
      cases u
      have hy0 : (planeToPair z).2 = 0 := halpha
      have hcoord := abs_planeToPair_snd_le_norm (x - z)
      have hpair : (planeToPair (x - z)).2 = (planeToPair x).2 := by
        rw [← planeToPairLinear_apply, map_sub]
        simp only [planeToPairLinear_apply, Prod.snd_sub, hy0, sub_zero]
      rw [hpair] at hcoord
      have hnorm : ‖x - z‖ < rs := by
        have h := hdist.trans_le (min_le_left rs ri)
        simpa [dist_eq_norm] using h
      have hy : |(planeToPair x).2| < rs := hcoord.trans_lt hnorm
      have hsheetmem := hsheet (planeToPair x).1 (planeToPair x).2 hy
      rw [← pairToPlane_planeToPair x] at ⊢
      exact Set.mem_iUnion.mpr ⟨Sum.inl (), hsheetmem⟩
  | inr n =>
      have hz : z = pairToPlane (periodicIsolatedPoint n) := halpha
      rw [hz] at hdist
      exact isolated_original_source_ball_subset_region n
        (Metric.ball_subset_ball (hroot n)
          (Metric.mem_ball.mpr (hdist.trans_le (min_le_right _ _))))

/-- This iff is about the literal canonical least-grid source union. Its
right side explicitly separates the two source-side uniformity obstructions;
none is inferred from F-periodicity or independent replacement atlases. -/
theorem canonical_nonescape_iff_uniform_sheet_and_isolated_grid_radius :
    HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership ↔
    (∃ rs ri : ℝ, 0 < rs ∧ 0 < ri ∧
      (∀ s y : ℝ, |y| < rs →
        pairToPlane (s, y) ∈ periodicCanonicalSheetSourceUnion) ∧
      (∀ n : ℤ, ri ≤ isolatedOriginalGridRadius n)) := by
  constructor
  · intro hnonescape
    obtain ⟨rs, hrs, hsheet⟩ :=
      canonical_nonescape_forces_sheet_only_lower_strip hnonescape
    obtain ⟨ri, hri, hroot⟩ :=
      canonical_nonescape_forces_uniform_original_isolated_grid_radius hnonescape
    exact ⟨rs, ri, hrs, hri, hsheet, hroot⟩
  · rintro ⟨rs, ri, hrs, hri, hsheet, hroot⟩
    exact canonical_nonescape_of_uniform_zeroFibre_tube (lt_min hrs hri)
      (zeroFibre_tube_of_sheet_strip_and_isolated_grid_radius hrs hri hsheet hroot)

/-- The isolated branch of the exact criterion can be stated as one finite
bound on the *actual least* certificate indices. -/
theorem canonical_nonescape_iff_sheet_strip_and_bounded_isolated_grid_index :
    HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership ↔
    ∃ rs : ℝ, ∃ N : ℕ, 0 < rs ∧
      (∀ s y : ℝ, |y| < rs →
        pairToPlane (s, y) ∈ periodicCanonicalSheetSourceUnion) ∧
      (∀ n : ℤ,
        reciprocalGridCanonicalOwnedCOVCellIndex periodicNSRSSkeleton
          periodicNSRSSkeleton_hasCleanStratumCompatibility
          periodicNSRSSkeleton_hasLocalStratumOwnership (Sum.inr n)
          (isolatedRootStratumPoint n) ≤ N) := by
  constructor
  · intro hnonescape
    obtain ⟨rs, hrs, hsheet⟩ :=
      canonical_nonescape_forces_sheet_only_lower_strip hnonescape
    obtain ⟨N, hbound⟩ :=
      canonical_nonescape_forces_bounded_original_isolated_grid_index hnonescape
    exact ⟨rs, N, hrs, hsheet, hbound⟩
  · rintro ⟨rs, N, hrs, hsheet, hbound⟩
    apply canonical_nonescape_iff_uniform_sheet_and_isolated_grid_radius.mpr
    refine ⟨rs, 1 / ((N : ℝ) + 1), hrs, by positivity, hsheet, ?_⟩
    intro n
    have hden :
        (reciprocalGridCanonicalOwnedCOVCellIndex periodicNSRSSkeleton
          periodicNSRSSkeleton_hasCleanStratumCompatibility
          periodicNSRSSkeleton_hasLocalStratumOwnership (Sum.inr n)
          (isolatedRootStratumPoint n) : ℝ) + 1 ≤ (N : ℝ) + 1 := by
      exact_mod_cast Nat.succ_le_succ (hbound n)
    unfold isolatedOriginalGridRadius
    exact one_div_le_one_div_of_le (by positivity) hden

#print axioms zeroFibre_tube_of_sheet_strip_and_isolated_grid_radius
#print axioms canonical_nonescape_iff_uniform_sheet_and_isolated_grid_radius
#print axioms canonical_nonescape_iff_sheet_strip_and_bounded_isolated_grid_index

end
end VPSP.N2PeriodicCanonicalTwoBranchNonescapeCriterion20260927
