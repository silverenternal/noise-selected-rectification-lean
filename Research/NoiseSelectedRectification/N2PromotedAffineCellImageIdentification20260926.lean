import Research.NoiseSelectedRectification.N1AffineConcreteFibrewiseFullCylinder20260924

/-!
# An actual promoted affine cell has an exact chart image

The generic near-level allocation only supplies measurable source inclusion,
so its disjointified cells cannot be fed to square COV as chart images.  The
affine promoted calibration is a useful positive instance: its tangent bases
are already pairwise disjoint, hence ordered disjointification is the
identity, and the physical cell is literally the inverse image of one
normal-window rectangle.  This file records that exact image identification
without extending it to the generic allocation.
-/

namespace VPSP.N2PromotedAffineCellImageIdentification20260926

open Set
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSCountableOwnershipCover
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.N1AffineUniformNormalConstant20260924
open VPSP.N1AffineDisjointifiedPositiveSquareCOV20260924
open VPSP.N1AffineExplicitFibrewisePhysicalReassembly20260924
open VPSP.N1AffineConcreteFibrewiseFullCylinder20260924

noncomputable section

theorem image_affineConcreteFibrewisePhysicalCell_eq_window_prod_base
    (q : affineSheetPlaneStratum ()) (R : ℝ)
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) :
    affineExplicitProductChart q ''
        affineConcreteFibrewisePhysicalCell q R A hnonescape hne n =
      affineUniformNormalWindow R ×ˢ
        affineEncodedJointImageTangentBase A hnonescape hne n := by
  unfold affineConcreteFibrewisePhysicalCell
  rw [image_affineExplicitFibrewisePhysicalCell_eq_coordinateCell]
  unfold fibrewiseDisjointifiedCoordinateCell
  rw [disjointifyCover_affineEncodedJointImageTangentBase_eq A hnonescape hne]

theorem affineConcreteFibrewisePhysicalCell_eq_inverse_image_window_prod_base
    (q : affineSheetPlaneStratum ()) (R : ℝ)
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) :
    affineConcreteFibrewisePhysicalCell q R A hnonescape hne n =
      affineExplicitProductChart q ⁻¹'
        (affineUniformNormalWindow R ×ˢ
          affineEncodedJointImageTangentBase A hnonescape hne n) := by
  unfold affineConcreteFibrewisePhysicalCell
  unfold affineExplicitFibrewisePhysicalCell
  unfold fibrewiseDisjointifiedCoordinateCell
  rw [disjointifyCover_affineEncodedJointImageTangentBase_eq A hnonescape hne]

end
end VPSP.N2PromotedAffineCellImageIdentification20260926

#print axioms
  VPSP.N2PromotedAffineCellImageIdentification20260926.image_affineConcreteFibrewisePhysicalCell_eq_window_prod_base
#print axioms
  VPSP.N2PromotedAffineCellImageIdentification20260926.affineConcreteFibrewisePhysicalCell_eq_inverse_image_window_prod_base
