import Research.NoiseSelectedRectification.G2_2AffineSelectedSourceFixedLocalCOV20260924
import Research.NoiseSelectedRectification.G2_2AffineSelectedGlobalCoordinateRectangle20260924

/-!
# Affine selected-square / canonical-local-cell incidence

At one affine-sheet centre, the actual strict-IFT selected source and a
canonical local COV cell can be shrunk together.  The explicit global
coordinate then contains a positive square whose ambient pullback lies in
both sources.

This is only a source-incidence interface.  It does not identify the square
with a derivative-kernel coordinate subcell, establish product-measure
transport, identify a live density, allocate a physical cell, or bound
`sliceCharge`.
-/

namespace VPSP.G2_2AffineSelectedCanonicalLocalCellIncidence20260924

open Set Metric
open VPSP.G2_2AffineSelectedSourceFixedLocalCOV20260924
open VPSP.G2_2AffineSelectedGlobalCoordinateBall20260924
open VPSP.G2_2AffineSelectedGlobalCoordinateRectangle20260924
open VPSP.G2_2AffineSelectedGlobalCoordinateBallMeasurable20260924
open VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P2NSRSCanonicalCellCover VPSP.P2NSRSLocalCOVCell
noncomputable section

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

/-- For every fixed affine-sheet centre and positive radius cap, there are a
canonical local COV certificate and a positive explicit global-coordinate
square.  Pulling this *same* square back through the explicit global inverse
lands both in the cell's local COV source and in the actual strict-IFT source
at that centre. -/
theorem exists_affineSelected_coordinateSquare_in_canonicalLocalCOVSource
    (q : affineSheetPlaneStratum ()) (R : ℝ) (hR : 0 < R) :
    ∃ r c δ : ℝ, 0 < r ∧ r ≤ R ∧ 0 < δ ∧
      IsCanonicalOwnedCOVCell affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility () q r c ∧
      ∀ p ∈ affineCoordinateSquare (affineSheetGlobalProductCoordinate (q : Plane)) δ,
        affineSheetGlobalProductCoordinateInv p ∈
          localCOVCellSource (q : Plane) r ∧
        affineSheetGlobalProductCoordinateInv p ∈
          (rankSelectedOrthogonalProductChart affineSheetPlaneForward
            (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
            (q : Plane)).source := by
  rcases exists_affineSheet_selectedSource_fixedLocalCOVCell q R hR with
    ⟨r, c, hr, hrR, hcell, hselected⟩
  rcases exists_affineCoordinateSquare_subset_globalCoordinateBall (q : Plane) hr with
    ⟨δ, hδ, hsquare⟩
  refine ⟨r, c, δ, hr, hrR, hδ, hcell, ?_⟩
  intro p hp
  have hball := hsquare hp
  rw [affineGlobalCoordinateBall_eq_preimage] at hball
  constructor
  · exact hball
  · exact hselected hball

end
end VPSP.G2_2AffineSelectedCanonicalLocalCellIncidence20260924

#print axioms VPSP.G2_2AffineSelectedCanonicalLocalCellIncidence20260924.exists_affineSelected_coordinateSquare_in_canonicalLocalCOVSource

