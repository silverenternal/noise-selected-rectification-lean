import Research.NoiseSelectedRectification.G2_2AffineSelectedSquareRawRectangleSetBridge20260924
import Research.NoiseSelectedRectification.G2_2AffineSelectedSquareCanonicalRNProduct20260924

/-!
# Affine selected-derivative/raw-preimage middleware

The selected RN source and the ambient raw rectangle live behind different
maps.  This file records the one containment that follows from the existing
selected-square/raw-rectangle inclusion: after applying the *same* selected
chart image and then taking the *same* derivative-equivalence preimage.  It
does not identify that derivative-coordinate preimage with the ambient raw
rectangle.
-/

namespace VPSP.G2_2AffineSelectedDerivativeRawPreimageMiddleware20260924

open Set MeasureTheory
open scoped ENNReal
open VPSP.G2_2AffineSelectedSquareRawRectangleSetBridge20260924
open VPSP.G2_2AffineSelectedSquareRawFrozenCOV20260924
open VPSP.G2_2AffineExplicitRawCoordinateBridge20260924
open VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P2NSRSEuclideanProductCoordinate

noncomputable section

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

/-- The selected derivative-coordinate source of the local global-coordinate
square is contained in the derivative-coordinate preimage of the enlarged
raw rectangle.  Both sides are subsets of the derivative-coordinate `Plane`;
the conclusion is deliberately not a containment in the ambient raw set. -/
theorem affineSelectedSquare_derivativePreimage_subset_derivativeRawPreimage
    (q : affineSheetPlaneStratum ()) {δ : ℝ} (hδ : 0 ≤ δ) :
    let hf : ContDiff ℝ 1 affineSheetNSRSSkeleton.forward :=
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num)
    let chart := euclideanRankSelectedProductChart affineSheetNSRSSkeleton.forward hf (q : Plane)
    let e := euclideanRankSelectedProductDerivativeEquiv affineSheetNSRSSkeleton.forward hf (q : Plane)
    let cell : Set Plane :=
      affineSquareAmbientPullback (affineSheetGlobalProductCoordinate (q : Plane)) δ
    e ⁻¹' (chart '' cell) ⊆ e ⁻¹' (chart ''
      affineExplicitRawRectangle
        (|((affineSheetGlobalProductCoordinate (q : Plane)).1)| + δ)
        (|((affineSheetGlobalProductCoordinate (q : Plane)).2)| + δ)) := by
  dsimp only
  apply Set.preimage_mono
  apply Set.image_mono
  exact affineSquareAmbientPullback_subset_affineExplicitRawRectangle
    (affineSheetGlobalProductCoordinate (q : Plane)) hδ

/-- Restricting a derivative-coordinate raw-preimage measure once more to the
selected derivative-coordinate source recovers exactly the selected source
measure.  The only input is the preceding typed containment; no density or
map equality between the raw and selected coordinate systems is asserted. -/
theorem affineSelectedSquare_restrict_derivativeRawPreimage_eq_selected
    (q : affineSheetPlaneStratum ()) {δ : ℝ} (hδ : 0 ≤ δ)
    (J : Plane → ℝ≥0∞) :
    let hf : ContDiff ℝ 1 affineSheetNSRSSkeleton.forward :=
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num)
    let chart := euclideanRankSelectedProductChart affineSheetNSRSSkeleton.forward hf (q : Plane)
    let e := euclideanRankSelectedProductDerivativeEquiv affineSheetNSRSSkeleton.forward hf (q : Plane)
    let cell : Set Plane :=
      affineSquareAmbientPullback (affineSheetGlobalProductCoordinate (q : Plane)) δ
    let C := e ⁻¹' (chart '' cell)
    let D := e ⁻¹' (chart '' affineExplicitRawRectangle
      (|((affineSheetGlobalProductCoordinate (q : Plane)).1)| + δ)
      (|((affineSheetGlobalProductCoordinate (q : Plane)).2)| + δ))
    ((volume.restrict D).restrict C).withDensity J =
      (volume.restrict C).withDensity J := by
  dsimp only
  rw [Measure.restrict_restrict_of_subset]
  exact affineSelectedSquare_derivativePreimage_subset_derivativeRawPreimage q hδ

end
end VPSP.G2_2AffineSelectedDerivativeRawPreimageMiddleware20260924

#print axioms VPSP.G2_2AffineSelectedDerivativeRawPreimageMiddleware20260924.affineSelectedSquare_derivativePreimage_subset_derivativeRawPreimage
#print axioms VPSP.G2_2AffineSelectedDerivativeRawPreimageMiddleware20260924.affineSelectedSquare_restrict_derivativeRawPreimage_eq_selected
