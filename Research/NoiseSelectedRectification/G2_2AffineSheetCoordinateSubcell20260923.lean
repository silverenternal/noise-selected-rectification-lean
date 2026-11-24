import Research.NoiseSelectedRectification.G2_2AffineSheetSkeleton20260923
import Research.NoiseSelectedRectification.P2NSRSEuclideanInverseCOV
import Research.NoiseSelectedRectification.P2NSRSCanonicalNormalTangentSections
import Research.NoiseSelectedRectification.P2NSRSOwnedLocalCOVCell
import Research.NoiseSelectedRectification.P2NSRSCanonicalCellCover

/-!
# Coordinate-side COV subcell for the affine-sheet calibration

At every literal point of the affine zero sheet, the derived Euclidean
rank-selected coordinate construction supplies a compact positive-radius
coordinate subcell.  This specializes the actual chart/inverse/C¹/COV
contract to the affine residual.  It is intentionally a coordinate-side
certificate: it does not assert that the image is an allocated physical
normal cylinder, nor does it identify the live pulled Gaussian density with
the toy coupled Gaussian envelope.
-/

namespace VPSP.G2_2AffineSheetCoordinateSubcell20260923

open MeasureTheory Set
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.P1CleanStratumLocalGeometry VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalCellCover VPSP.P2NSRSOwnedLocalCOVCell
open VPSP.P2NSRSCanonicalNormalTangentSections
open VPSP.P2NSRSEuclideanProductCoordinate VPSP.P2NSRSEuclideanInverseCOV

noncomputable section

abbrev Plane := NSRSAmbient 2

/-- Every literal affine-sheet point has a compact, positive-radius Euclidean
coordinate cell on which the actual inverse is Lipschitz, agrees with the
actual chart inverse, is `C¹`, recognizes the exact affine sheet as the zero
normal slice, and satisfies the square change-of-variables formula. -/
theorem exists_affineSheet_compact_owned_euclideanCoordinateCOVCell
    (x : affineSheetPlaneStratum ()) :
    ∃ K : NNReal, ∃ r : ℝ, 0 < r ∧
      let q0 := euclideanRankSelectedProductCoordinate affineSheetPlaneForward
        (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
        (x : Plane) (x : Plane)
      let C := Metric.closedBall q0 r
      IsCompact C ∧ MeasurableSet C ∧
      LipschitzOnWith K
        (euclideanRankSelectedProductCoordinateLocalInverse affineSheetPlaneForward
          (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
          (x : Plane)) C ∧
      C ⊆ (euclideanRankSelectedProductChart affineSheetPlaneForward
        (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
        (x : Plane)).target ∧
      (∀ q ∈ C,
        euclideanRankSelectedProductCoordinateLocalInverse affineSheetPlaneForward
          (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
          (x : Plane) q =
          (euclideanRankSelectedProductChart affineSheetPlaneForward
            (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
            (x : Plane)).symm q ∧
        ContDiffAt ℝ 1
          (euclideanRankSelectedProductCoordinateLocalInverse affineSheetPlaneForward
            (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
            (x : Plane)) q ∧
        (euclideanRankSelectedProductCoordinateLocalInverse affineSheetPlaneForward
          (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
          (x : Plane) q ∈ affineSheetPlaneStratum () ↔
          q.fst = derivativeRangeProjection (fderiv ℝ affineSheetPlaneForward (x : Plane))
            (affineSheetPlaneForward (x : Plane)))) ∧
      ∀ g : Plane → ℝ,
        ∫ z in (euclideanRankSelectedProductCoordinateLocalInverse affineSheetPlaneForward
          (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
          (x : Plane)) '' C, g z =
          ∫ w in (euclideanRankSelectedProductDerivativeEquiv affineSheetPlaneForward
            (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
            (x : Plane)) ⁻¹' C,
            |(fderiv ℝ (fun v =>
              euclideanRankSelectedProductCoordinateLocalInverse affineSheetPlaneForward
                (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
                (x : Plane)
                ((euclideanRankSelectedProductDerivativeEquiv affineSheetPlaneForward
                  (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
                  (x : Plane)) v)) w).det| *
              g (euclideanRankSelectedProductCoordinateLocalInverse affineSheetPlaneForward
                (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
                (x : Plane)
                ((euclideanRankSelectedProductDerivativeEquiv affineSheetPlaneForward
                  (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
                  (x : Plane)) w)) := by
  exact exists_compact_owned_euclideanLocalInverseCOVCell affineSheetNSRSSkeleton
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility
    affineSheetNSRSSkeleton_hasLocalStratumOwnership () x.property
    (canonicalTargetToAmbient affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility (x : Plane))

end
end VPSP.G2_2AffineSheetCoordinateSubcell20260923

#print axioms VPSP.G2_2AffineSheetCoordinateSubcell20260923.exists_affineSheet_compact_owned_euclideanCoordinateCOVCell
