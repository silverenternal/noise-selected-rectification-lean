import Research.NoiseSelectedRectification.N1PeriodicCanonicalRootWindowSourceSeparation20260927
import Research.NoiseSelectedRectification.N2PeriodicSelectedStrictIFTSource20260927

/-! A necessary uniform ball *inside Mathlib's actual chosen strict-IFT
neighborhoods* at every periodic isolated root. This is sharper than
pointwise openness and refers to the original canonical least-grid sources. -/

namespace VPSP.N1PeriodicChosenIFTSourceNonescapeObstruction20260927

open Set Metric
open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSCanonicalGridCOV
open VPSP.P2NSRSLocalCOVCell
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.N2PeriodicIsolatedOriginalSourceUniformity20260927
open VPSP.N2PeriodicSelectedStrictIFTSource20260927
open VPSP.N1PeriodicCanonicalRootWindowSourceSeparation20260927

noncomputable section

/-- Each actual least-grid isolated source ball is contained in the literal
`Classical.choose` strict-IFT approximating neighborhood. -/
theorem original_isolated_grid_ball_subset_chosen_IFT_source (n : ℤ) :
    Metric.ball (pairToPlane (periodicIsolatedPoint n))
      (isolatedOriginalGridRadius n) ⊆
      Classical.choose (periodicSelectedImplicitData
        (pairToPlane (periodicIsolatedPoint n))).hasStrictFDerivAt.approximates_deriv_on_open_nhds := by
  have hcert := reciprocalGridCanonicalOwnedCOVCellIndex_spec
    periodicNSRSSkeleton periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership (Sum.inr n)
    (isolatedRootStratumPoint n)
  have hsource := hcert.2.2.1
  rw [← periodic_rankSelected_source_eq_chosen_approximating_neighborhood]
  change Metric.ball (pairToPlane (periodicIsolatedPoint n))
      (isolatedOriginalGridRadius n) ⊆ _
  simpa only [isolatedOriginalGridRadius,
    isolatedRootStratumPoint, localCOVCellSource,
    periodicNSRSSkeleton] using hsource

/-- Canonical nonescape requires one radius common to the actual chosen
strict-IFT neighborhoods at all isolated roots. -/
theorem canonical_nonescape_forces_uniform_chosen_IFT_root_source
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership) :
    ∃ r : ℝ, 0 < r ∧ ∀ n : ℤ,
      Metric.ball (pairToPlane (periodicIsolatedPoint n)) r ⊆
        Classical.choose (periodicSelectedImplicitData
          (pairToPlane (periodicIsolatedPoint n))).hasStrictFDerivAt.approximates_deriv_on_open_nhds := by
  obtain ⟨r, hr, hgrid⟩ :=
    canonical_nonescape_forces_uniform_original_isolated_grid_radius hnonescape
  refine ⟨r, hr, ?_⟩
  intro n
  exact (Metric.ball_subset_ball (hgrid n)).trans
    (original_isolated_grid_ball_subset_chosen_IFT_source n)

/-- A concrete sequence of holes in the *actual selected* strict-IFT
neighborhoods disproves canonical nonescape. It suffices to test reciprocal
radii, so the witness is countable and directly checkable. -/
theorem no_canonical_nonescape_of_chosen_IFT_root_source_holes
    (hholes : ∀ N : ℕ, ∃ (n : ℤ) (x : Plane),
      x ∈ Metric.ball (pairToPlane (periodicIsolatedPoint n))
        (1 / ((N : ℝ) + 1)) ∧
      x ∉ Classical.choose (periodicSelectedImplicitData
        (pairToPlane (periodicIsolatedPoint n))).hasStrictFDerivAt.approximates_deriv_on_open_nhds) :
    ¬ HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership := by
  intro hnonescape
  obtain ⟨r, hr, hsource⟩ :=
    canonical_nonescape_forces_uniform_chosen_IFT_root_source hnonescape
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
  obtain ⟨n, x, hx, hout⟩ := hholes N
  apply hout
  exact hsource n (Metric.ball_subset_ball hN.le hx)

/-- Equivalent discrete formulation of the open uniform-radius obstruction:
nonescape forces a single finite bound on the actual least reciprocal-grid
indices of all isolated roots. -/
theorem canonical_nonescape_forces_bounded_original_isolated_grid_index
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership) :
    ∃ N : ℕ, ∀ n : ℤ,
      reciprocalGridCanonicalOwnedCOVCellIndex periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership (Sum.inr n)
        (isolatedRootStratumPoint n) ≤ N := by
  obtain ⟨a, ha, hrad⟩ :=
    canonical_nonescape_forces_uniform_original_isolated_grid_radius hnonescape
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt ha
  refine ⟨N, ?_⟩
  intro n
  let j := reciprocalGridCanonicalOwnedCOVCellIndex periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership (Sum.inr n)
    (isolatedRootStratumPoint n)
  by_contra hnot
  have hgt : N + 1 ≤ j := Nat.succ_le_of_lt (Nat.lt_of_not_ge hnot)
  have hden : (N : ℝ) + 1 ≤ (j : ℝ) + 1 := by
    exact_mod_cast Nat.succ_le_succ (Nat.le_of_lt (Nat.lt_of_not_ge hnot))
  have hsmall : isolatedOriginalGridRadius n ≤ 1 / ((N : ℝ) + 1) := by
    unfold isolatedOriginalGridRadius
    exact one_div_le_one_div_of_le (by positivity) hden
  have hlow := hrad n
  linarith

#print axioms canonical_nonescape_forces_uniform_chosen_IFT_root_source
#print axioms no_canonical_nonescape_of_chosen_IFT_root_source_holes
#print axioms canonical_nonescape_forces_bounded_original_isolated_grid_index

end
end VPSP.N1PeriodicChosenIFTSourceNonescapeObstruction20260927
