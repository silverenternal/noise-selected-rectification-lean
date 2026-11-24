import Research.NoiseSelectedRectification.N2AffinePhysicalImageMeasurability20260926
import Research.NoiseSelectedRectification.N2AffineHausdorffImageReassembly20260926

/-!
# Finite affine physical-allocation budget

For the explicit affine calibration, the physical image cells are measurable,
pairwise disjoint, and reassemble to one full cylinder.  Consequently every
finite head of image volumes is bounded by that cylinder volume.  This is a
positive finite-allocation bridge: no owner-containment or chart-injectivity
premise is passed by the caller, since both are discharged by the explicit
affine chart and the exact reassembly theorem.
-/
namespace VPSP.N2AffineFinitePhysicalAllocationBudget20260926

open Set MeasureTheory
open scoped BigOperators ENNReal
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.N1AffineExplicitFibrewisePhysicalReassembly20260924
open VPSP.N1AffineConcreteFibrewiseFullCylinder20260924
open VPSP.N1AffineUniformNormalConstant20260924
open VPSP.N2AffinePhysicalImageMeasurability20260926
open VPSP.N2AffineHausdorffImageReassembly20260926
open VPSP.N1AffineExplicitFibrewiseLocalMass20260924
open VPSP.N2PromotedAffineCellImageIdentification20260926

noncomputable section

/-- Every finite head of explicit affine physical image cells consumes at most
    the volume of the complete fixed-normal-window cylinder. -/
theorem finset_sum_volume_affinePhysicalImage_le_fullCylinder
    (q : affineSheetPlaneStratum ()) (R : ℝ)
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (head : Finset ℕ) :
    (∑ n ∈ head, volume (affineExplicitProductChart q ''
      affineConcreteFibrewisePhysicalCell q R A hnonescape hne n)) ≤
      volume (affineUniformNormalWindow R ×ˢ (Set.univ : Set ℝ)) := by
  let cell := fun n =>
    affineExplicitProductChart q ''
      affineConcreteFibrewisePhysicalCell q R A hnonescape hne n
  have hmeas : ∀ n, MeasurableSet (cell n) := by
    intro n
    exact measurableSet_image_affineConcreteFibrewisePhysicalCell
      q R A hnonescape hne n
  have hdisj : Pairwise (Function.onFun Disjoint cell) := by
    exact pairwiseDisjoint_image_affineConcreteFibrewisePhysicalCell
      q R A hnonescape hne
  have hsum : (∑' n, volume (cell n)) = volume (⋃ n, cell n) := by
    exact (measure_iUnion hdisj hmeas).symm
  have hfin : (∑ n ∈ head, volume (cell n)) ≤ ∑' n, volume (cell n) := by
    exact ENNReal.sum_le_tsum head
  calc
    (∑ n ∈ head, volume (affineExplicitProductChart q ''
        affineConcreteFibrewisePhysicalCell q R A hnonescape hne n)) =
        ∑ n ∈ head, volume (cell n) := by rfl
    _ ≤ ∑' n, volume (cell n) := hfin
    _ = volume (⋃ n, cell n) := hsum
    _ = volume (affineUniformNormalWindow R ×ˢ (Set.univ : Set ℝ)) := by
      rw [show (⋃ n, cell n) =
          (⋃ n, affineExplicitProductChart q ''
            affineConcreteFibrewisePhysicalCell q R A hnonescape hne n) by rfl]
      rw [iUnion_image_affineConcreteFibrewisePhysicalCell_eq_window_prod_univ
        q R A hnonescape hne]


/-- The corresponding finite-head weighted physical mass is charged directly
    to the reassembled affine H¹ budget.  The local affine COV estimate and
    the exact encoded-image reassembly discharge owner containment and image
    injectivity for this instance. -/
theorem finset_sum_weighted_affinePhysicalMass_le_uniform_mul_fullHausdorff
    (q : affineSheetPlaneStratum ()) (R : ℝ) (hR : 0 ≤ R)
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (head : Finset ℕ) :
    (∑ n ∈ head, (∫⁻ z in affineConcreteFibrewisePhysicalCell q R A
      hnonescape hne n, affineExplicitFibrewisePhysicalWeight q z ∂volume)) ≤
      affineUniformNormalDeterminantConstant R *
        Measure.euclideanHausdorffMeasure 1
          (⋃ n, affineEncodedJointImage A hnonescape hne n) := by
  have hterm : ∀ n, (∫⁻ z in affineConcreteFibrewisePhysicalCell q R A
      hnonescape hne n, affineExplicitFibrewisePhysicalWeight q z ∂volume) ≤
      affineUniformNormalDeterminantConstant R *
        Measure.euclideanHausdorffMeasure 1
          (affineEncodedJointImage A hnonescape hne n) := by
    intro n
    exact lintegral_affineConcreteFibrewisePhysicalCell_le_uniformConstant_mul_sameCrossImage
      q R hR A hnonescape hne n
  calc
    (∑ n ∈ head, (∫⁻ z in affineConcreteFibrewisePhysicalCell q R A
        hnonescape hne n, affineExplicitFibrewisePhysicalWeight q z ∂volume)) ≤
        ∑ n ∈ head, affineUniformNormalDeterminantConstant R *
          Measure.euclideanHausdorffMeasure 1
            (affineEncodedJointImage A hnonescape hne n) := by
      exact Finset.sum_le_sum (fun n hn => hterm n)
    _ ≤ ∑' n, affineUniformNormalDeterminantConstant R *
          Measure.euclideanHausdorffMeasure 1
            (affineEncodedJointImage A hnonescape hne n) := by
      exact ENNReal.sum_le_tsum head
    _ = affineUniformNormalDeterminantConstant R *
          (∑' n, Measure.euclideanHausdorffMeasure 1
            (affineEncodedJointImage A hnonescape hne n)) := by
      rw [ENNReal.tsum_mul_left]
    _ = affineUniformNormalDeterminantConstant R *
          Measure.euclideanHausdorffMeasure 1
            (⋃ n, affineEncodedJointImage A hnonescape hne n) := by
      rw [euclideanHausdorffMeasure_one_iUnion_affineEncodedJointImage_eq_tsum]

end
end VPSP.N2AffineFinitePhysicalAllocationBudget20260926

#print axioms VPSP.N2AffineFinitePhysicalAllocationBudget20260926.finset_sum_volume_affinePhysicalImage_le_fullCylinder
#print axioms VPSP.N2AffineFinitePhysicalAllocationBudget20260926.finset_sum_weighted_affinePhysicalMass_le_uniform_mul_fullHausdorff
