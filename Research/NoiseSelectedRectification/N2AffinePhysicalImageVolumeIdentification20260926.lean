import Research.NoiseSelectedRectification.N2AffinePhysicalImageMeasurability20260926

namespace VPSP.N2AffinePhysicalImageVolumeIdentification20260926

open Set MeasureTheory
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.N1AffineExplicitFibrewisePhysicalReassembly20260924
open VPSP.N1AffineConcreteFibrewiseFullCylinder20260924
open VPSP.N1AffineUniformNormalConstant20260924
open VPSP.N2AffinePhysicalImageMeasurability20260926
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership

noncomputable section

/-- The complete promoted affine image has exactly the expected window×base
volume.  This is an affine-instance identity; it makes no generic claim about
disjointified image allocations. -/
theorem volume_iUnion_image_affineConcreteFibrewisePhysicalCell_eq_window_prod_univ_volume
    (q : affineSheetPlaneStratum ()) (R : ℝ)
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) :
    volume (⋃ n, affineExplicitProductChart q ''
      affineConcreteFibrewisePhysicalCell q R A hnonescape hne n) =
      volume (affineUniformNormalWindow R ×ˢ (Set.univ : Set ℝ)) := by
  rw [iUnion_image_affineConcreteFibrewisePhysicalCell_eq_window_prod_univ
    q R A hnonescape hne]

end
end VPSP.N2AffinePhysicalImageVolumeIdentification20260926

#print axioms VPSP.N2AffinePhysicalImageVolumeIdentification20260926.volume_iUnion_image_affineConcreteFibrewisePhysicalCell_eq_window_prod_univ_volume
