import Research.NoiseSelectedRectification.N1AffineConcreteFibrewiseFullCylinder20260924

/-!
# Affine tangent Hausdorff reassembly

The encoded affine tangent-base family is already pairwise disjoint and
measurable.  This file records its exact H¹ countable reassembly separately
from ambient-volume and Gaussian transport.  The resulting identity is
deliberately allowed to be infinite on the noncompact full tangent axis.
-/

namespace VPSP.N2AffineHausdorffImageReassembly20260926

open Set MeasureTheory
open scoped ENNReal
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.N1AffineConcreteFibrewiseFullCylinder20260924
open VPSP.N1AffineJointImageTangentBaseProducer20260924
open VPSP.G1_2AffineCrossIndexedOneTimeImageReassembly20260924

noncomputable section

theorem euclideanHausdorffMeasure_one_iUnion_affineEncodedJointImage_eq_tsum
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) :
    Measure.euclideanHausdorffMeasure 1
        (⋃ n, affineEncodedJointImage A hnonescape hne n) =
      ∑' n, Measure.euclideanHausdorffMeasure 1
        (affineEncodedJointImage A hnonescape hne n) := by
  have hpair : Pairwise (Function.onFun Disjoint
      (affineEncodedJointImage A hnonescape hne)) := by
    intro n m hnm
    apply pairwiseDisjoint_affineJointImage A hnonescape hne
    intro hpair
    apply hnm
    calc
      n = Nat.pair (Nat.unpair n).1 (Nat.unpair n).2 :=
        (Nat.pair_unpair n).symm
      _ = Nat.pair (Nat.unpair m).1 (Nat.unpair m).2 := by rw [hpair]
      _ = m := Nat.pair_unpair m
  apply measure_iUnion hpair
  intro n
  exact measurableSet_affineJointImage A hnonescape hne
    (Nat.unpair n).1 (Nat.unpair n).2

end
end VPSP.N2AffineHausdorffImageReassembly20260926

#print axioms VPSP.N2AffineHausdorffImageReassembly20260926.euclideanHausdorffMeasure_one_iUnion_affineEncodedJointImage_eq_tsum
