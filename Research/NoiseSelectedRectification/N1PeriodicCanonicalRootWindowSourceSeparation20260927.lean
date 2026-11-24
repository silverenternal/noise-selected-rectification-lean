import Research.NoiseSelectedRectification.N1PeriodicCanonicalIsolatedRootWindowOwnership20260927
import Research.NoiseSelectedRectification.N1PeriodicCanonicalSheetOnlyLowerBand20260927
import Research.NoiseSelectedRectification.N2PeriodicOriginalIsolatedFullSourceLikelihood20260927
import Research.NoiseSelectedRectification.N1PeriodicCanonicalIsolatedUniformBallNecessity20260927

/-! The determinant sign excludes the *entire original canonical sheet
source union* from a fixed open neighbourhood of all isolated roots. This is
independent of near-level allocation and any nonescape assumption. -/

namespace VPSP.N1PeriodicCanonicalRootWindowSourceSeparation20260927

open Set
open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCanonicalGridCOV
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSLocalCOVCell
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.N2PeriodicCanonicalChartDetGerm20260927
open VPSP.N2PeriodicFrozenProjectionDistortion20260927
open VPSP.N1PeriodicCanonicalIsolatedRootWindowOwnership20260927
open VPSP.N1PeriodicCanonicalSheetOnlyLowerBand20260927
open VPSP.N2PeriodicOriginalIsolatedFullSourceLikelihood20260927
open VPSP.N2PeriodicIsolatedOriginalSourceUniformity20260927
open VPSP.N2PeriodicCanonicalBallProjection20260927

noncomputable section

/-- The actual sheet least-grid source never enters the negative-determinant
window surrounding the isolated zero-height-one roots. -/
theorem sheetCanonicalSource_disjoint_rootWindow :
    Disjoint periodicCanonicalSheetSourceUnion isolatedRootSineHeightWindow := by
  rw [Set.disjoint_left]
  intro z hzsheet hwindow
  obtain ⟨x, hx⟩ := Set.mem_iUnion.mp hzsheet
  have hdet := canonical_grid_signed_det_pos periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership (Sum.inl ()) x z hx
  let s₀ := (planeToPair (x : Plane)).1
  have hxcenter : (x : Plane) = pairToPlane (s₀, 0) := by
    rw [← pairToPlane_planeToPair (x : Plane)]
    congr 1
    exact Prod.ext rfl x.property
  rw [hxcenter, show pairToPlane (s₀, 0) =
    pairToPlane (periodicSheetPoint s₀) from rfl,
    periodicCanonicalChart_det_at_sheet_germ] at hdet
  have hG : 0 < 1 + Real.sin (Real.pi * s₀) ^ 2 := by positivity
  have hD : 0 < periodicFrozenNormalProjectionNumerator s₀
      (planeToPair z).1 (planeToPair z).2 := by
    simpa using (lt_div_iff₀ hG).mp hdet
  exact (not_lt_of_ge hD.le) (frozenNumerator_neg_on_rootWindow s₀ hwindow)

/-- On the root window, membership in the full original canonical union is
exactly membership in its literal isolated-root least-grid source subunion. -/
theorem canonical_region_iff_isolated_fullSource_on_rootWindow
    {z : Plane} (hz : z ∈ isolatedRootSineHeightWindow) :
    z ∈ canonicalPhysicalRegion periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership ↔
      z ∈ originalIsolatedGridFullSource := by
  constructor
  · intro hregion
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hregion
    cases a with
    | inl u =>
        cases u
        exact False.elim ((Set.disjoint_left.mp sheetCanonicalSource_disjoint_rootWindow)
          ha hz)
    | inr k =>
        obtain ⟨x, hx⟩ := Set.mem_iUnion.mp ha
        have hxroot : x = isolatedRootStratumPoint k := Subtype.ext x.property
        subst x
        exact Set.mem_iUnion.mpr ⟨k, hx⟩
  · intro hsource
    exact originalIsolatedGridFullSource_subset_canonicalRegion hsource

/-- A point vertically aligned with one isolated root cannot enter a
different isolated root's selected source ball, since every such ball has
radius at most one half and distinct integer roots are at least one apart. -/
theorem vertical_root_point_fullSource_has_own_source
    (n : ℤ) (t : ℝ)
    (hz : pairToPlane ((n : ℝ), 1 + t) ∈ originalIsolatedGridFullSource) :
    pairToPlane ((n : ℝ), 1 + t) ∈
      reciprocalGridCanonicalOwnedCOVCellSource periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership (Sum.inr n)
        (isolatedRootStratumPoint n) := by
  obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hz
  by_cases hmn : m = n
  · subst m
    exact hm
  exfalso
  have hrad := periodic_isolated_canonical_radius_le_half m
    (isolatedRootStratumPoint m)
  have hdist : dist (pairToPlane ((n : ℝ), 1 + t))
      (pairToPlane (periodicIsolatedPoint m)) < 1 / 2 := by
    exact (show dist (pairToPlane ((n : ℝ), 1 + t))
      (pairToPlane (periodicIsolatedPoint m)) <
        isolatedOriginalGridRadius m by
          simpa [reciprocalGridCanonicalOwnedCOVCellSource,
            localCOVCellSource, isolatedOriginalGridRadius,
            isolatedRootStratumPoint] using hm).trans_le hrad
  have hcoord := abs_planeToPair_fst_le_norm
    (pairToPlane ((n : ℝ), 1 + t) -
      pairToPlane (periodicIsolatedPoint m))
  have habs : |(n : ℝ) - (m : ℝ)| < 1 / 2 := by
    have hpair : (planeToPair (pairToPlane ((n : ℝ), 1 + t) -
        pairToPlane (periodicIsolatedPoint m))).1 = (n : ℝ) - (m : ℝ) := by
      rw [← planeToPairLinear_apply, map_sub,
        planeToPairLinear_apply, planeToPairLinear_apply,
        planeToPair_pairToPlane, planeToPair_pairToPlane]
      rfl
    rw [hpair] at hcoord
    exact hcoord.trans_lt (by simpa [dist_eq_norm] using hdist)
  have hsep : m + 1 ≤ n ∨ n + 1 ≤ m := by omega
  rcases hsep with hleft | hright
  · have hcast : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hleft
    have hab := (abs_lt.mp habs).2
    linarith
  · have hcast : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hright
    have hab := (abs_lt.mp habs).1
    linarith

/-- If the original canonical union contains one common ball around every
isolated root, then the individual least-grid radii have a common positive
lower bound. Other roots and sheet sources cannot repair a tiny chosen root
source in the root window. -/
theorem uniform_canonical_root_union_balls_force_uniform_original_grid_radius
    {r : ℝ} (hr : 0 < r)
    (hball : ∀ n : ℤ,
      Metric.ball (pairToPlane (periodicIsolatedPoint n)) r ⊆
        canonicalPhysicalRegion periodicNSRSSkeleton
          periodicNSRSSkeleton_hasCleanStratumCompatibility
          periodicNSRSSkeleton_hasLocalStratumOwnership) :
    ∃ a : ℝ, 0 < a ∧ ∀ n : ℤ, a ≤ isolatedOriginalGridRadius n := by
  let a := min r (1 / 4) / 4
  have ha : 0 < a := by dsimp [a]; positivity
  have haquarter : a < 1 / 4 := by
    dsimp [a]
    have hle := min_le_right r (1 / 4 : ℝ)
    linarith
  have har : 2 * a < r := by
    dsimp [a]
    have hle := min_le_left r (1 / 4 : ℝ)
    linarith
  refine ⟨a, ha, ?_⟩
  intro n
  let z : Plane := pairToPlane ((n : ℝ), 1 + a)
  have hdist : dist z (pairToPlane (periodicIsolatedPoint n)) < r := by
    have hsub : z - pairToPlane (periodicIsolatedPoint n) =
        pairToPlane (0, a) := by
      calc
        z - pairToPlane (periodicIsolatedPoint n) =
            pairToPlaneLinear ((n : ℝ), 1 + a) -
              pairToPlaneLinear (periodicIsolatedPoint n) := by
                simp [z, pairToPlaneLinear_apply]
        _ = pairToPlaneLinear (0, a) := by
          rw [← map_sub]
          congr 1
          ext <;> simp [periodicIsolatedPoint]
        _ = pairToPlane (0, a) := by rw [pairToPlaneLinear_apply]
    rw [dist_eq_norm, hsub]
    have hnorm := norm_pairToPlane_le_sqrt_two_prod_norm (0, a)
    have hprod : ‖((0 : ℝ), a)‖ = a := by simp [Prod.norm_def, abs_of_pos ha, ha.le]
    rw [hprod] at hnorm
    have hsqrt : Real.sqrt 2 ≤ 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ)), Real.sqrt_nonneg 2]
    nlinarith
  have hwindow : z ∈ isolatedRootSineHeightWindow := by
    change |Real.sin (Real.pi * (planeToPair z).1)| +
      2 * |(planeToPair z).2 - 1| < 1
    simp only [z, planeToPair_pairToPlane]
    rw [mul_comm Real.pi (n : ℝ), Real.sin_int_mul_pi]
    simpa [abs_of_pos ha] using
      (show 2 * a < 1 by linarith)
  have hregion := hball n (Metric.mem_ball.mpr hdist)
  have hsource := (canonical_region_iff_isolated_fullSource_on_rootWindow hwindow).mp
    hregion
  have hown := vertical_root_point_fullSource_has_own_source n a hsource
  have hownDist : dist z (pairToPlane (periodicIsolatedPoint n)) <
      isolatedOriginalGridRadius n := by
    simpa [reciprocalGridCanonicalOwnedCOVCellSource,
      localCOVCellSource, isolatedOriginalGridRadius,
      isolatedRootStratumPoint, z] using hown
  have hcoord := abs_planeToPair_snd_le_norm
    (z - pairToPlane (periodicIsolatedPoint n))
  have hcoordinate : (planeToPair (z - pairToPlane
      (periodicIsolatedPoint n))).2 = a := by
    rw [← planeToPairLinear_apply, map_sub,
      planeToPairLinear_apply, planeToPairLinear_apply,
      planeToPair_pairToPlane, planeToPair_pairToPlane]
    simp [periodicIsolatedPoint]
  rw [hcoordinate, abs_of_pos ha] at hcoord
  exact (hcoord.trans_lt (by simpa [dist_eq_norm] using hownDist)).le

/-- Therefore canonical nonescape itself forces a uniform positive lower
bound on the literal least-grid radii at every isolated integer root. -/
theorem canonical_nonescape_forces_uniform_original_isolated_grid_radius
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership) :
    ∃ a : ℝ, 0 < a ∧ ∀ n : ℤ, a ≤ isolatedOriginalGridRadius n := by
  obtain ⟨r, hr, hballs⟩ :=
    VPSP.N1PeriodicCanonicalIsolatedUniformBallNecessity20260927.canonical_nonescape_forces_uniform_isolated_root_union_balls hnonescape
  exact uniform_canonical_root_union_balls_force_uniform_original_grid_radius
    hr hballs

#print axioms sheetCanonicalSource_disjoint_rootWindow
#print axioms canonical_region_iff_isolated_fullSource_on_rootWindow
#print axioms vertical_root_point_fullSource_has_own_source
#print axioms canonical_nonescape_forces_uniform_original_isolated_grid_radius

end
end VPSP.N1PeriodicCanonicalRootWindowSourceSeparation20260927
