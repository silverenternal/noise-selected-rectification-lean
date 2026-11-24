import Research.NoiseSelectedRectification.G1_2FloorRefinedAnchoredSliceAllocation20260923
import Research.NoiseSelectedRectification.G1_2AffineSheetAnchoredAllocation20260923
import Research.NoiseSelectedRectification.G2_2LocalIntrinsicGqDensityFloor20260923

/-!
# Floor-refined anchored allocation for the concrete affine sheet

The affine sheet has constant normal rank throughout the ambient plane.  Thus
its relative fixed-rank local intrinsic-density floors are ordinary ambient
neighbourhood floors.  Feeding one shrunken open floor neighbourhood per
zero-fibre point into the existing refined source/window assembly gives an
anchored allocation whose literal actual zero-slice image is contained in its
selected floor domain.

This remains solely a zero-fibre/floor-containment result.  It carries no
canonical allocation index, charge, or tube conclusion.
-/
namespace VPSP.G1_2AffineSheetFloorRefinedAllocation20260923

open Filter Topology Set MeasureTheory
open scoped ENNReal
open VPSP.G1_2FloorRefinedAnchoredSliceAllocation20260923
open VPSP.G1_2ZeroFibreAnchoredSliceAllocation20260923
open VPSP.G1_2AffineSheetAnchoredAllocation20260923
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2LocalIntrinsicGqDensityFloor20260923
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSClosedGridTaylor
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSPhysicalBaseIncidence
open VPSP.P2NSRSCountableOwnershipCover
open VPSP.G1_2RefinedSourceWindowCover20260921
open VPSP.G1_2RefinedSourceWindowCountableAllocation20260921
open VPSP.P2NSRSRefinedCommonNormalRankAreaAssembly20260921
open VPSP.P2ActualTangentSliceArea

noncomputable section

abbrev Plane := NSRSAmbient 2

/-- Every affine-sheet zero-fibre point belongs to the unique literal stratum. -/
theorem affineSheet_zeroFibre_subset_stratum :
    affineSheetNSRSSkeleton.zeroFibre ⊆ affineSheetPlaneStratum () := by
  rw [affineSheetNSRSSkeleton_zeroFibre]

/-- A relative fixed-rank floor at an affine-sheet fibre point can be shrunk
into an ambient open floor domain, because the normal rank is globally one. -/
theorem exists_affineSheet_open_floorDomain_at_zeroFibre
    (q : ℕ) (x : affineSheetNSRSSkeleton.zeroFibre) :
    ∃ c : ℝ≥0∞, 0 < c ∧ ∃ V : Set Plane,
      IsOpen V ∧ (x : Plane) ∈ V ∧
      ∀ z ∈ V, c ≤ ENNReal.ofReal
        (closedGridDerivedIntrinsicGqIntegrand q affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1 z) := by
  obtain ⟨c, hc, U, hU, hfloor⟩ :=
    exists_local_rankLocus_ennreal_density_floor_at_stratum_anchor q
      affineSheetNSRSSkeleton affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      () (x : Plane) (affineSheet_zeroFibre_subset_stratum x.property)
  have hrank : {z : Plane | affineSheetNSRSSkeleton.normalRank z =
      affineSheetNSRSSkeleton.normalRank (x : Plane)} = Set.univ := by
    ext z
    simp only [mem_setOf_eq, mem_univ, iff_true]
    rw [affineSheet_normalRank_eq_one, affineSheet_normalRank_eq_one]
  have hUnhds : U ∈ 𝓝 (x : Plane) := by
    simpa [hrank] using hU
  rcases mem_nhds_iff.mp hUnhds with ⟨V, hVU, hVopen, hxV⟩
  exact ⟨c, hc, V, hVopen, hxV, fun z hz => hfloor z (hVU hz)⟩

/- The local floor result above is intentionally separate from the existing
anchored allocation: the latter receives an existentially chosen common
window, while floor refinement needs an assembly constructor parameterized by
these particular floor windows. -/

end
end VPSP.G1_2AffineSheetFloorRefinedAllocation20260923

#print axioms VPSP.G1_2AffineSheetFloorRefinedAllocation20260923.affineSheet_zeroFibre_subset_stratum
#print axioms VPSP.G1_2AffineSheetFloorRefinedAllocation20260923.exists_affineSheet_open_floorDomain_at_zeroFibre
