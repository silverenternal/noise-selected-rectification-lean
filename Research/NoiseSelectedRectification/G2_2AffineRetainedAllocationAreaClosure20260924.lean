import Research.NoiseSelectedRectification.G2_2AffineCommonWindowRetainedAllocation20260924
import Research.NoiseSelectedRectification.G2_2AffineLabelZeroCanonicalChildLocalization20260924

/-!
# Retained affine allocation to the label-zero area certificate

This is the literal composition unlocked by retaining the common inverse
window and its neighbourhood proof in the real affine allocation.  The only
remaining geometric input is that one named canonical child is a relative
neighbourhood of the same label-zero centre in the zero fibre.
-/

namespace VPSP.G2_2AffineRetainedAllocationAreaClosure20260924

open Filter MeasureTheory Set Topology
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G1_2AffineJointCanonicalChildBridge20260924
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924
open VPSP.G2_2AffineSelectedGlobalCoordinateRectangle20260924
open VPSP.G2_2AffineSelectedSquareRawFrozenCOV20260924
open VPSP.G2_2AffineSelectedSquareAreaBallShrink20260924
open VPSP.G2_2AffineSameCrossImageAreaCertificate20260924
open VPSP.G2_2AffineRetainedRadiusAreaCertificate20260924
open VPSP.G2_2AffineCommonWindowRetainedAllocation20260924
open VPSP.G2_2AffineLabelZeroCanonicalChildLocalization20260924

noncomputable section

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

/-- The real retained allocation feeds the complete label-zero selected-square
area chain.  No inverse window, topology, area radius, allocation, centre, or
slice map is supplied by the caller. -/
theorem AffineCommonWindowRetainedAllocation.exists_labelZero_areaCertificate
    {q : ℕ} (P : AffineCommonWindowRetainedAllocation q)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (k : ℕ)
    (hlocal : affineCanonicalChild hnonescape affineSheet_zeroFibre_nonempty k ∈
      𝓝[affineSheetNSRSSkeleton.zeroFibre]
        (P.A.allocation.anchored.center 0 : Plane)) :
    ∃ r c δ : ℝ,
      AffineSelectedSquareCommonCertifiedWindow P.A 0
        (P.commonInverseWindow 0)
        (Classical.choice (exists_affineAnchoredCertifiedAreaWindow P.A 0)) r c δ ∧
      AffineSameCrossImageAreaCertificate P.A hnonescape
        affineSheet_zeroFibre_nonempty
        (affineSquareAmbientPullback
          (affineSheetGlobalProductCoordinate
            (P.A.allocation.anchored.center 0 : Plane)) δ) 0 k := by
  let Warea := Classical.choice (exists_affineAnchoredCertifiedAreaWindow P.A 0)
  simpa only [Warea] using
    exists_labelZero_selectedSquare_sameCrossImageAreaCertificate
      P.A P.firstCell (P.commonInverseWindow 0)
      (P.commonInverseNeighborhood 0) Warea hnonescape
      affineSheet_zeroFibre_nonempty k hlocal

end
end VPSP.G2_2AffineRetainedAllocationAreaClosure20260924

#print axioms VPSP.G2_2AffineRetainedAllocationAreaClosure20260924.AffineCommonWindowRetainedAllocation.exists_labelZero_areaCertificate
