import Research.NoiseSelectedRectification.N2PeriodicCanonicalTwoBranchNonescapeCriterion20260927

/-! Explicit source holes above a root when its actual least-grid radius is
small. This concerns the original `Classical.choose` allocation. -/

namespace VPSP.N2PeriodicOriginalRootVerticalHole20260927

open Set Metric
open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCanonicalGridCOV
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSLocalCOVCell
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.P2NSRSPeriodicSheetDerivative
open VPSP.N2PeriodicIsolatedOriginalSourceUniformity20260927
open VPSP.N1PeriodicCanonicalRootWindowSourceSeparation20260927
open VPSP.N1PeriodicCanonicalIsolatedRootWindowOwnership20260927
open VPSP.N2PeriodicOriginalIsolatedFullSourceLikelihood20260927

noncomputable section

/-- The vertical point directly above a root is absent from the full
original canonical union whenever its height increment reaches the root's
literal least-grid radius. Neither the sheet nor another root can fill this
hole. -/
theorem vertical_root_hole_of_radius_le
    (n : ℤ) (t : ℝ) (ht : 0 < t) (htsmall : t < 1 / 4)
    (hradius : isolatedOriginalGridRadius n ≤ t) :
    pairToPlane ((n : ℝ), 1 + t) ∉
      canonicalPhysicalRegion periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership := by
  let z := pairToPlane ((n : ℝ), 1 + t)
  have hwindow : z ∈ isolatedRootSineHeightWindow := by
    change |Real.sin (Real.pi * (planeToPair z).1)| +
      2 * |(planeToPair z).2 - 1| < 1
    simp only [z, planeToPair_pairToPlane]
    rw [mul_comm Real.pi (n : ℝ), Real.sin_int_mul_pi]
    simpa [abs_of_pos ht] using (show 2 * t < 1 by linarith)
  intro hregion
  have hsource := (canonical_region_iff_isolated_fullSource_on_rootWindow hwindow).mp
    hregion
  have hown := vertical_root_point_fullSource_has_own_source n t hsource
  have hdist : dist z (pairToPlane (periodicIsolatedPoint n)) <
      isolatedOriginalGridRadius n := by
    simpa [reciprocalGridCanonicalOwnedCOVCellSource,
      localCOVCellSource, isolatedOriginalGridRadius,
      isolatedRootStratumPoint, z] using hown
  have hcoord := abs_planeToPair_snd_le_norm
    (z - pairToPlane (periodicIsolatedPoint n))
  have hcoordinate : (planeToPair (z - pairToPlane
      (periodicIsolatedPoint n))).2 = t := by
    rw [← planeToPairLinear_apply, map_sub,
      planeToPairLinear_apply, planeToPairLinear_apply,
      planeToPair_pairToPlane, planeToPair_pairToPlane]
    simp [periodicIsolatedPoint]
  rw [hcoordinate, abs_of_pos ht] at hcoord
  have htlt : t < isolatedOriginalGridRadius n :=
    hcoord.trans_lt (by simpa [dist_eq_norm] using hdist)
  exact (not_lt_of_ge hradius) htlt

/-- If the literal isolated-root least-grid indices are unbounded, every
reciprocal scale below one quarter has a concrete canonical source hole
directly above some root. This gives an explicit falsification target for
the outstanding `hnonescape` premise. -/
theorem vertical_root_holes_of_unbounded_grid_indices
    (hunbounded : ∀ N : ℕ, ∃ n : ℤ,
      N < reciprocalGridCanonicalOwnedCOVCellIndex periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership (Sum.inr n)
        (isolatedRootStratumPoint n)) :
    ∀ N : ℕ, 4 ≤ N → ∃ n : ℤ,
      pairToPlane ((n : ℝ), 1 + 1 / ((N : ℝ) + 1)) ∉
        canonicalPhysicalRegion periodicNSRSSkeleton
          periodicNSRSSkeleton_hasCleanStratumCompatibility
          periodicNSRSSkeleton_hasLocalStratumOwnership := by
  intro N hN
  obtain ⟨n, hn⟩ := hunbounded N
  refine ⟨n, vertical_root_hole_of_radius_le n
    (1 / ((N : ℝ) + 1)) (by positivity) ?_ ?_⟩
  · have hNr : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hden : (5 : ℝ) ≤ (N : ℝ) + 1 := by linarith
    have hpos : 0 < (N : ℝ) + 1 := by positivity
    have hle : 1 / ((N : ℝ) + 1) ≤ 1 / (5 : ℝ) :=
      one_div_le_one_div_of_le (by norm_num) hden
    linarith
  · unfold isolatedOriginalGridRadius
    have hden : (N : ℝ) + 1 ≤
        (reciprocalGridCanonicalOwnedCOVCellIndex periodicNSRSSkeleton
          periodicNSRSSkeleton_hasCleanStratumCompatibility
          periodicNSRSSkeleton_hasLocalStratumOwnership (Sum.inr n)
          (isolatedRootStratumPoint n) : ℝ) + 1 := by
      exact_mod_cast Nat.succ_le_succ hn.le
    exact one_div_le_one_div_of_le (by positivity) hden

/-- At the vertical source hole the periodic residual has a single scalar
component, independent of the integer root label. -/
theorem vertical_root_residual_formula (n : ℤ) (t : ℝ) :
    periodicNSRSSkeleton.residual (pairToPlane ((n : ℝ), 1 + t)) =
      pairToPlane (0, t * (1 + t)) := by
  change periodicPlaneForward (pairToPlane ((n : ℝ), 1 + t)) -
    periodicPlaneTarget = _
  have hsin : Real.sin (Real.pi * (n : ℝ)) = 0 := by
    rw [mul_comm Real.pi (n : ℝ), Real.sin_int_mul_pi]
  have hzero : pairToPlane (0, 0) = 0 := by simp [pairToPlane]
  simp only [periodicPlaneForward, periodicPlaneTarget,
    planeToPair_pairToPlane, hzero, sub_zero]
  congr 1
  ext <;> simp [periodicMixedForward, hsin] <;> ring

theorem vertical_root_residual_norm (n : ℤ) (t : ℝ) (ht : 0 ≤ t) :
    ‖periodicNSRSSkeleton.residual (pairToPlane ((n : ℝ), 1 + t))‖ =
      t * (1 + t) := by
  rw [vertical_root_residual_formula]
  have hsq := norm_sq_pairToPlane 0 (t * (1 + t))
  have hnonneg := norm_nonneg (pairToPlane (0, t * (1 + t)))
  have hq : 0 ≤ t * (1 + t) := mul_nonneg ht (by linarith)
  nlinarith [sq_nonneg (‖pairToPlane (0, t * (1 + t))‖ - t * (1 + t))]

/-- An unbounded actual least-grid index sequence yields arbitrarily small
true-residual points outside the original canonical source union. The
counterexample points are explicitly vertical above isolated roots. -/
theorem unbounded_grid_indices_give_vertical_nonescape_witnesses
    (hunbounded : ∀ N : ℕ, ∃ n : ℤ,
      N < reciprocalGridCanonicalOwnedCOVCellIndex periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership (Sum.inr n)
        (isolatedRootStratumPoint n)) :
    ∀ ε : ℝ, 0 < ε → ∃ n : ℤ, ∃ t : ℝ,
      0 < t ∧
      ‖periodicNSRSSkeleton.residual (pairToPlane ((n : ℝ), 1 + t))‖ < ε ∧
      pairToPlane ((n : ℝ), 1 + t) ∉
        canonicalPhysicalRegion periodicNSRSSkeleton
          periodicNSRSSkeleton_hasCleanStratumCompatibility
          periodicNSRSSkeleton_hasLocalStratumOwnership := by
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt (by positivity : 0 < ε / 2)
  let N := max 4 M
  have hN : 4 ≤ N := Nat.le_max_left _ _
  have hMN : M ≤ N := Nat.le_max_right _ _
  obtain ⟨n, hn⟩ := hunbounded N
  let t : ℝ := 1 / ((N : ℝ) + 1)
  have ht : 0 < t := by dsimp [t]; positivity
  have htquarter : t < 1 / 4 := by
    have hNr : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hden : (5 : ℝ) ≤ (N : ℝ) + 1 := by linarith
    have hle : t ≤ 1 / (5 : ℝ) :=
      one_div_le_one_div_of_le (by norm_num) hden
    linarith
  have htε : t < ε / 2 := by
    have hden : (M : ℝ) + 1 ≤ (N : ℝ) + 1 := by
      exact_mod_cast Nat.succ_le_succ hMN
    have hle : t ≤ 1 / ((M : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) hden
    exact lt_of_le_of_lt hle hM
  have hradius : isolatedOriginalGridRadius n ≤ t := by
    unfold isolatedOriginalGridRadius t
    have hden : (N : ℝ) + 1 ≤
        (reciprocalGridCanonicalOwnedCOVCellIndex periodicNSRSSkeleton
          periodicNSRSSkeleton_hasCleanStratumCompatibility
          periodicNSRSSkeleton_hasLocalStratumOwnership (Sum.inr n)
          (isolatedRootStratumPoint n) : ℝ) + 1 := by
      exact_mod_cast Nat.succ_le_succ hn.le
    exact one_div_le_one_div_of_le (by positivity) hden
  refine ⟨n, t, ht, ?_, vertical_root_hole_of_radius_le n t ht
    htquarter hradius⟩
  rw [vertical_root_residual_norm n t ht.le]
  nlinarith [sq_nonneg t]

#print axioms vertical_root_hole_of_radius_le
#print axioms vertical_root_holes_of_unbounded_grid_indices
#print axioms vertical_root_residual_formula
#print axioms vertical_root_residual_norm
#print axioms unbounded_grid_indices_give_vertical_nonescape_witnesses

end
end VPSP.N2PeriodicOriginalRootVerticalHole20260927
