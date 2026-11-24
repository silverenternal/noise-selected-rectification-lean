import Research.NoiseSelectedRectification.N2AffineSelectedGlobalCoordinateAllocation20260926
import Research.NoiseSelectedRectification.P2NSRSPeriodicSheetDerivative
import Research.NoiseSelectedRectification.P2NSRSNearLevelFrozenGramInterface

/-!
The true affine canonical parents are ambient Euclidean balls.  Product
metric balls in `ℝ × ℝ` are squares, so matching centers and radii does not
identify the two source families.  The actual least-index allocation does,
however, commute exactly with the global affine coordinate transport.
-/

namespace VPSP.N2AffineCanonicalSourceVsProductBall20260927

open Set Metric
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicSheetDerivative
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSCanonicalGridCOV
open VPSP.P2NSRSLocalCOVCell
open VPSP.P2NSRSCountableOwnershipCover
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924
open VPSP.N2AffineSelectedGlobalCoordinateAllocation20260926

noncomputable section

/-- A product ball and the inverse image of an ambient Euclidean ball differ
at every positive radius, already at the origin. -/
theorem product_ball_ne_euclidean_plane_ball (r : ℝ) (hr : 0 < r) :
    Metric.ball (0 : ℝ × ℝ) r ≠
      (pairToPlane ⁻¹' Metric.ball (0 : VPSP.P2NSRSPositiveWitnessOwnership.Plane) r) := by
  intro heq
  let p : ℝ × ℝ := (3 * r / 4, 3 * r / 4)
  have hp : p ∈ Metric.ball (0 : ℝ × ℝ) r := by
    simp only [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, max_lt_iff]
    dsimp [p]
    constructor <;> rw [sub_zero] <;> rw [abs_of_nonneg (by positivity)] <;> linarith
  have hp' := congrArg (fun S : Set (ℝ × ℝ) => p ∈ S) heq
  have hplane : pairToPlane p ∈ Metric.ball (0 : VPSP.P2NSRSPositiveWitnessOwnership.Plane) r := hp'.mp hp
  have hnorm : ‖pairToPlane p‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using hplane
  have hsquare := norm_sq_pairToPlane p.1 p.2
  dsimp [p] at hsquare
  have hnonneg : 0 ≤ ‖pairToPlane p‖ := norm_nonneg _
  nlinarith

/-- The physical parent set of the actual canonical enumeration, with no
change of enumeration or ownership rule. -/
def affineCanonicalPhysicalSource
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) :
    Set (ℝ × ℝ) :=
  affineSheetGlobalProductCoordinateInv ⁻¹'
    nearLevelCanonicalAllocationSource affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n

/-- The actual parent is exactly a Euclidean disk in physical coordinates.
Its center and radius come from the already-selected canonical source index. -/
theorem affine_canonical_physical_source_eq_euclidean_disk
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) :
    let i := nearLevelCanonicalAllocationIndex affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n
    affineCanonicalPhysicalSource hnonescape hne n =
      {p : ℝ × ℝ | ‖pairToPlane (p.2, p.1) - (i.2 : NSRSAmbient 2)‖ <
        1 / ((reciprocalGridCanonicalOwnedCOVCellIndex affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility
          affineSheetNSRSSkeleton_hasLocalStratumOwnership i.1 i.2 : ℝ) + 1)} := by
  intro i
  ext p
  simp only [affineCanonicalPhysicalSource, Set.mem_preimage, Set.mem_setOf_eq]
  rw [nearLevelCanonicalAllocationSource_eq_canonicalSourceOfIndex]
  change affineSheetGlobalProductCoordinateInv p ∈
    Metric.ball (i.2 : NSRSAmbient 2)
      (1 / ((reciprocalGridCanonicalOwnedCOVCellIndex affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        affineSheetNSRSSkeleton_hasLocalStratumOwnership i.1 i.2 : ℝ) + 1)) ↔ _
  simp only [Metric.mem_ball, dist_eq_norm, affineSheetGlobalProductCoordinateInv]

/-- Inverse image preserves the first-index source subtraction exactly. -/
theorem affine_selected_global_cell_eq_disjointify_physical_source
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) :
    affineSelectedGlobalCell hnonescape hne n =
      disjointifyCover (affineCanonicalPhysicalSource hnonescape hne) n := by
  ext p
  simp only [affineSelectedGlobalCell, nearLevelCanonicalAllocatedCell, Set.mem_image, disjointifyCover,
    affineCanonicalPhysicalSource, Set.mem_preimage, Set.mem_sdiff, Set.mem_iUnion]
  constructor
  · rintro ⟨z, hz, hp⟩
    subst p
    rw [affineSheetGlobalProductCoordinate_left_inv]
    exact hz
  · intro hp
    exact ⟨affineSheetGlobalProductCoordinateInv p, hp,
      affineSheetGlobalProductCoordinate_right_inv p⟩

end
end VPSP.N2AffineCanonicalSourceVsProductBall20260927

#print axioms VPSP.N2AffineCanonicalSourceVsProductBall20260927.product_ball_ne_euclidean_plane_ball
#print axioms VPSP.N2AffineCanonicalSourceVsProductBall20260927.affine_selected_global_cell_eq_disjointify_physical_source

#print axioms VPSP.N2AffineCanonicalSourceVsProductBall20260927.affine_canonical_physical_source_eq_euclidean_disk
