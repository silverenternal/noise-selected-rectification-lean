import Research.NoiseSelectedRectification.N2AffineCanonicalSourceVsProductBall20260927
import Research.NoiseSelectedRectification.N2FlatBallIncidenceLocalization20260927
import Research.NoiseSelectedRectification.N2AffineSelectedCompactCoreSourceTube20260926

/-! Projection stability and least-index zero incidence for the original
canonical affine Euclidean-disk source family. -/

namespace VPSP.N2AffineDiskIncidenceLocalization20260927

open Set Metric
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicSheetDerivative
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation VPSP.P2NSRSCountableOwnershipCover
open VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924
open VPSP.N2AffineSelectedGlobalCoordinateAllocation20260926
open VPSP.N2AffineCanonicalSourceVsProductBall20260927
open VPSP.N2CanonicalSelectedBoundaryOwner20260927
open VPSP.N2ActualSelectedTailPriorMass20260926

noncomputable section

private theorem pairToPlane_sub_center (a t c : ℝ) :
    pairToPlane (t, a) - pairToPlane (c, 0) = pairToPlane (t - c, a) := by
  rw [← pairToPlaneLinear_apply, ← pairToPlaneLinear_apply,
    ← pairToPlaneLinear_apply, ← map_sub]
  congr 1
  ext <;> simp

private theorem disk_projection_dist_le (a t c : ℝ) :
    dist (pairToPlane (t, 0)) (pairToPlane (c, 0)) ≤
      dist (pairToPlane (t, a)) (pairToPlane (c, 0)) := by
  rw [dist_eq_norm, dist_eq_norm, pairToPlane_sub_center,
    pairToPlane_sub_center]
  have h0 := norm_sq_pairToPlane (t - c) 0
  have ha := norm_sq_pairToPlane (t - c) a
  nlinarith [sq_nonneg a, norm_nonneg (pairToPlane (t - c, 0)),
    norm_nonneg (pairToPlane (t - c, a))]

/-- Orthogonal projection to the zero line preserves every actual affine
canonical disk parent, with its original center and radius. -/
theorem affine_projection_mem_canonical_physical_source
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ)
    {p : ℝ × ℝ} (hp : p ∈ affineCanonicalPhysicalSource hnonescape hne n) :
    ((0 : ℝ), p.2) ∈ affineCanonicalPhysicalSource hnonescape hne n := by
  let i := nearLevelCanonicalAllocationIndex affineSheetNSRSSkeleton
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility
    affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n
  have hcenterZero : (planeToPair (i.2 : NSRSAmbient 2)).2 = 0 := i.2.property
  have hcenter : (i.2 : NSRSAmbient 2) =
      pairToPlane ((planeToPair (i.2 : NSRSAmbient 2)).1, 0) := by
    rw [← hcenterZero, pairToPlane_planeToPair]
  rw [affine_canonical_physical_source_eq_euclidean_disk] at hp ⊢
  change ‖pairToPlane (p.2, 0) - (i.2 : NSRSAmbient 2)‖ < _ at ⊢
  change ‖pairToPlane (p.2, p.1) - (i.2 : NSRSAmbient 2)‖ < _ at hp
  rw [hcenter] at hp ⊢
  exact lt_of_le_of_lt (by simpa only [dist_eq_norm] using
    disk_projection_dist_le p.1 p.2 (planeToPair (i.2 : NSRSAmbient 2)).1) hp

/-- Actual selected cell or an earlier selected cell owns the projected zero
endpoint of every point in a true affine disk-selected cell. -/
def affinePriorOwnerZeroTrace
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) : Set (ℝ × ℝ) :=
  (affineSelectedGlobalCell hnonescape hne n ∩ {p | p.1 = 0}) ∪
    ⋃ k ∈ (Finset.range n : Set ℕ),
      (affineSelectedGlobalCell hnonescape hne k ∩ {p | p.1 = 0})

theorem affine_projection_mem_priorOwnerZeroTrace
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ)
    {p : ℝ × ℝ} (hp : p ∈ affineSelectedGlobalCell hnonescape hne n) :
    ((0 : ℝ), p.2) ∈ affinePriorOwnerZeroTrace hnonescape hne n := by
  let q : ℝ × ℝ := (0, p.2)
  rw [affine_selected_global_cell_eq_disjointify_physical_source] at hp
  have hqSource : q ∈ affineCanonicalPhysicalSource hnonescape hne n :=
    affine_projection_mem_canonical_physical_source hnonescape hne n hp.1
  by_cases hqCell : q ∈ disjointifyCover (affineCanonicalPhysicalSource hnonescape hne) n
  · exact Or.inl ⟨by rwa [affine_selected_global_cell_eq_disjointify_physical_source], rfl⟩
  · obtain ⟨k, hk, hkCell⟩ :=
      exists_earlier_disjointified_owner_of_source_not_cell
        (affineCanonicalPhysicalSource hnonescape hne) n hqSource hqCell
    exact Or.inr (Set.mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hk,
      ⟨by rwa [affine_selected_global_cell_eq_disjointify_physical_source], rfl⟩⟩)

/-- Matching-scale localization of the actual affine selected cell. -/
theorem affine_selected_sublevel_subset_priorOwnerThickening
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ)
    {t : ℝ} (ht : 0 < t) :
    affineSelectedGlobalCell hnonescape hne n ∩ {p | |p.1| ≤ t} ⊆
      Metric.thickening (2 * t) (affinePriorOwnerZeroTrace hnonescape hne n) := by
  intro p hp
  apply Metric.mem_thickening_iff.mpr
  refine ⟨((0 : ℝ), p.2), affine_projection_mem_priorOwnerZeroTrace
    hnonescape hne n hp.1, ?_⟩
  have hdist : dist p ((0 : ℝ), p.2) = |p.1| := by
    rw [Prod.dist_eq]
    simp
  rw [hdist]
  exact lt_of_le_of_lt hp.2 (by linarith)

/-- One physical incidence union for the original affine canonical cells. -/
def affineDiskIncidenceTube
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (N : ℕ) (t : ℝ) :
    Set (ℝ × ℝ) :=
  ⋃ n ∈ {n : ℕ | N ≤ n},
    affineSelectedGlobalCell hnonescape hne n ∩
      Metric.thickening (2 * t) (affinePriorOwnerZeroTrace hnonescape hne n)

theorem affine_selected_tail_sublevel_subset_incidenceTube
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (N : ℕ)
    {t : ℝ} (ht : 0 < t) :
    allocatedTail (affineSelectedGlobalCell hnonescape hne) N ∩
      {p | |p.1| ≤ t} ⊆ affineDiskIncidenceTube hnonescape hne N t := by
  intro p hp
  obtain ⟨n, hn, hcell⟩ := mem_iUnion₂.mp hp.1
  exact mem_iUnion₂.mpr ⟨n, hn, ⟨hcell,
    affine_selected_sublevel_subset_priorOwnerThickening hnonescape hne n ht
      ⟨hcell, hp.2⟩⟩⟩

end
end VPSP.N2AffineDiskIncidenceLocalization20260927

#print axioms VPSP.N2AffineDiskIncidenceLocalization20260927.affine_projection_mem_canonical_physical_source
#print axioms VPSP.N2AffineDiskIncidenceLocalization20260927.affine_projection_mem_priorOwnerZeroTrace

#print axioms VPSP.N2AffineDiskIncidenceLocalization20260927.affine_selected_tail_sublevel_subset_incidenceTube
