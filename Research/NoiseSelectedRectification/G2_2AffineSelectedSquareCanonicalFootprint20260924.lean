import Research.NoiseSelectedRectification.G2_2AffineSelectedCanonicalLocalCellIncidence20260924
import Research.NoiseSelectedRectification.G2_2AffineSelectedSquareRawFrozenCOV20260924
import Research.NoiseSelectedRectification.G2_2CoordinateCellExactPreimage20260923

/-!
# Affine selected-square canonical-footprint interface

At one affine-sheet centre the common selected/canonical local source square
can be used as the physical `cell` in the canonical coordinate-subcell API.
This supplies its Borel footprint and the exact set preimage identity from the
Euclidean inverse-COV domain to that footprint.

It does not provide a product-measure transport, cylindrical normal domain,
live density equality, allocated child, or `sliceCharge` bound.
-/

namespace VPSP.G2_2AffineSelectedSquareCanonicalFootprint20260924

open Set MeasureTheory
open VPSP.G2_2AffineSelectedCanonicalLocalCellIncidence20260924
open VPSP.G2_2AffineSelectedSquareRawFrozenCOV20260924
open VPSP.G2_2AffineSelectedGlobalCoordinateRectangle20260924
open VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924
open VPSP.G2_2CoordinateCellExactPreimage20260923
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSLocalCOVCell
open VPSP.P2NSRSCanonicalCellCover VPSP.P2NSRSCanonicalNormalTangentSections
open VPSP.P2NSRSEuclideanProductCoordinate

noncomputable section

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

/-- A common selected/canonical local source square has an actual Borel
canonical derivative-coordinate footprint.  The Euclidean inverse-COV
preimage of the chart image of this *same physical square* is exactly the
preimage of that footprint through the explicit derivative/`WithLp` map. -/
theorem exists_affineSelected_square_canonicalFootprint_preimage
    (q : affineSheetPlaneStratum ()) (R : ℝ) (hR : 0 < R) :
    ∃ r c δ : ℝ, 0 < r ∧ r ≤ R ∧ 0 < δ ∧
      IsCanonicalOwnedCOVCell affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility () q r c ∧
      let cell : Set Plane :=
        affineSquareAmbientPullback (affineSheetGlobalProductCoordinate (q : Plane)) δ
      MeasurableSet cell ∧
      cell ⊆ localCOVCellSource (q : Plane) r ∧
      cell ⊆ (euclideanRankSelectedProductChart affineSheetPlaneForward
        (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
        (q : Plane)).source ∧
      MeasurableSet (canonicalOwnedCoordinateSubcell affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility (q : Plane) cell) ∧
      let hf : ContDiff ℝ 1 affineSheetNSRSSkeleton.forward :=
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num)
      let chart := euclideanRankSelectedProductChart affineSheetNSRSSkeleton.forward hf (q : Plane)
      let e := euclideanRankSelectedProductDerivativeEquiv affineSheetNSRSSkeleton.forward hf (q : Plane)
      let T := fun w : Plane => WithLp.ofLp (e w)
      e ⁻¹' (chart '' cell) = T ⁻¹'
        (canonicalOwnedCoordinateSubcell affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility (q : Plane) cell) := by
  rcases exists_affineSelected_coordinateSquare_in_canonicalLocalCOVSource q R hR with
    ⟨r, c, δ, hr, hrR, hδ, hcert, hmem⟩
  let cell : Set Plane :=
    affineSquareAmbientPullback (affineSheetGlobalProductCoordinate (q : Plane)) δ
  have hcell : MeasurableSet cell := by
    exact measurableSet_affineSquareAmbientPullback _ _
  have hlocal : cell ⊆ localCOVCellSource (q : Plane) r := by
    intro z hz
    change affineSheetGlobalProductCoordinate z ∈
      affineCoordinateSquare (affineSheetGlobalProductCoordinate (q : Plane)) δ at hz
    have hzlocal := (hmem (affineSheetGlobalProductCoordinate z) hz).1
    rw [affineSheetGlobalProductCoordinate_left_inv] at hzlocal
    exact hzlocal
  have hselected : cell ⊆
      (rankSelectedOrthogonalProductChart affineSheetPlaneForward
        (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
        (q : Plane)).source := by
    intro z hz
    change affineSheetGlobalProductCoordinate z ∈
      affineCoordinateSquare (affineSheetGlobalProductCoordinate (q : Plane)) δ at hz
    have hzselected := (hmem (affineSheetGlobalProductCoordinate z) hz).2
    rw [affineSheetGlobalProductCoordinate_left_inv] at hzselected
    exact hzselected
  refine ⟨r, c, δ, hr, hrR, hδ, hcert, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [cell] using hcell
  · simpa [cell] using hlocal
  · rw [euclideanRankSelectedProductChart_source]
    simpa [cell] using hselected
  · simpa [cell] using (measurableSet_canonicalOwnedCoordinateSubcell affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership () q r c hcert hcell hlocal)
  · simpa [cell] using (euclideanCoordinateCell_eq_preimage_canonicalOwnedCoordinateSubcell
      affineSheetNSRSSkeleton affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      (q : Plane) cell)

end
end VPSP.G2_2AffineSelectedSquareCanonicalFootprint20260924

#print axioms VPSP.G2_2AffineSelectedSquareCanonicalFootprint20260924.exists_affineSelected_square_canonicalFootprint_preimage
