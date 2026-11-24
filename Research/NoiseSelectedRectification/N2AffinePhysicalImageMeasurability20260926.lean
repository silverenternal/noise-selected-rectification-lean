import Research.NoiseSelectedRectification.N2PromotedAffineCellImageIdentification20260926
import Research.NoiseSelectedRectification.N1AffineWeightedPhysicalIntrinsicReassembly20260924

/-! Measurability of the exact promoted affine physical image.

This is a small positive-instance atom for the N2 image interface.  It uses
the already proved affine image identification and does not infer any image
identity for the generic disjointified allocation.
-/

namespace VPSP.N2AffinePhysicalImageMeasurability20260926

open Set MeasureTheory
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSCountableOwnershipCover
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.N1AffineExplicitFibrewisePhysicalReassembly20260924
open VPSP.N1AffineConcreteFibrewiseFullCylinder20260924
open VPSP.N1AffineUniformNormalConstant20260924
open VPSP.N2PromotedAffineCellImageIdentification20260926

noncomputable section

theorem measurableSet_image_affineConcreteFibrewisePhysicalCell
    (q : affineSheetPlaneStratum ()) (R : ℝ)
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) :
    MeasurableSet (affineExplicitProductChart q ''
      affineConcreteFibrewisePhysicalCell q R A hnonescape hne n) := by
  rw [image_affineConcreteFibrewisePhysicalCell_eq_window_prod_base
    q R A hnonescape hne n]
  exact (measurableSet_Icc.prod
    (measurableSet_affineEncodedJointImageTangentBase A hnonescape hne n))

theorem measurableSet_iUnion_image_affineConcreteFibrewisePhysicalCell
    (q : affineSheetPlaneStratum ()) (R : ℝ)
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) :
    MeasurableSet (⋃ n, affineExplicitProductChart q ''
      affineConcreteFibrewisePhysicalCell q R A hnonescape hne n) := by
  exact MeasurableSet.iUnion (fun n =>
    measurableSet_image_affineConcreteFibrewisePhysicalCell
      q R A hnonescape hne n)

theorem pairwiseDisjoint_image_affineConcreteFibrewisePhysicalCell
    (q : affineSheetPlaneStratum ()) (R : ℝ)
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) :
    Pairwise (Function.onFun Disjoint (fun n =>
      affineExplicitProductChart q ''
        affineConcreteFibrewisePhysicalCell q R A hnonescape hne n)) := by
  intro n m hnm
  refine Set.disjoint_left.2 ?_
  intro y hyn hym
  rcases hyn with ⟨x, hx, hxy⟩
  rcases hym with ⟨z, hz, hzy⟩
  have hxz : x = z :=
    (affineExplicitProductChart_leftInverse q).injective (hxy.trans hzy.symm)
  subst z
  exact Set.disjoint_left.1
    (pairwiseDisjoint_affineConcreteFibrewisePhysicalCell
      q R A hnonescape hne hnm) hx hz

theorem volume_iUnion_image_affineConcreteFibrewisePhysicalCell_eq_tsum
    (q : affineSheetPlaneStratum ()) (R : ℝ)
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) :
    volume (⋃ n, affineExplicitProductChart q ''
      affineConcreteFibrewisePhysicalCell q R A hnonescape hne n) =
      ∑' n, volume (affineExplicitProductChart q ''
        affineConcreteFibrewisePhysicalCell q R A hnonescape hne n) := by
  exact measure_iUnion
    (pairwiseDisjoint_image_affineConcreteFibrewisePhysicalCell
      q R A hnonescape hne)
    (fun n => measurableSet_image_affineConcreteFibrewisePhysicalCell
      q R A hnonescape hne n)

theorem iUnion_image_affineConcreteFibrewisePhysicalCell_eq_window_prod_univ
    (q : affineSheetPlaneStratum ()) (R : ℝ)
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) :
    (⋃ n, affineExplicitProductChart q ''
      affineConcreteFibrewisePhysicalCell q R A hnonescape hne n) =
      affineUniformNormalWindow R ×ˢ (Set.univ : Set ℝ) := by
  rw [← Set.image_iUnion]
  rw [iUnion_affineConcreteFibrewisePhysicalCell_eq_fullCylinder]
  rw [Set.image_preimage_eq _
    (affineExplicitProductChart_rightInverse q).surjective]

end
end VPSP.N2AffinePhysicalImageMeasurability20260926

#print axioms
  VPSP.N2AffinePhysicalImageMeasurability20260926.measurableSet_image_affineConcreteFibrewisePhysicalCell
#print axioms
  VPSP.N2AffinePhysicalImageMeasurability20260926.measurableSet_iUnion_image_affineConcreteFibrewisePhysicalCell
#print axioms
  VPSP.N2AffinePhysicalImageMeasurability20260926.pairwiseDisjoint_image_affineConcreteFibrewisePhysicalCell
#print axioms
  VPSP.N2AffinePhysicalImageMeasurability20260926.volume_iUnion_image_affineConcreteFibrewisePhysicalCell_eq_tsum
#print axioms
  VPSP.N2AffinePhysicalImageMeasurability20260926.iUnion_image_affineConcreteFibrewisePhysicalCell_eq_window_prod_univ
