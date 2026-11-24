import Research.NoiseSelectedRectification.N1AffineTangentGaussianPhysicalIntrinsicClosure20260924
import Research.NoiseSelectedRectification.N1AffineExplicitFirstCoordinateGaussianMarginal20260924

/-!
# Normalized affine cylinder and finite-head intrinsic budgets

This file composes three statements about literally the same explicit affine
chart and translated-raw weight:

* the pair-indexed physical owners cover the fixed normal-coordinate cylinder;
* their raw mass is bounded by the zero-fibre intrinsic measure;
* the whole-plane normalizer is exactly `pi` and the first chart coordinate is
  standard Gaussian.

Consequently the probability of the full cylinder, and of every finite head
of its literal pair owners, is controlled by the same intrinsic zero-fibre
charge.  The exact Gaussian marginal turns this into a lower bound on that
charge expressed without any physical integral.  No live selected density is
identified with the explicit normalized law.
-/

namespace VPSP.N1AffineNormalizedIntrinsicCylinderBudget20260924

open Set MeasureTheory
open scoped ENNReal BigOperators
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSCountableOwnershipCover VPSP.P2NSRSIntrinsicGqBudget
open VPSP.P2NSRSCanonicalSliceCharge
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineSheetCanonicalLabelDimension20260924
open VPSP.N1AffineExplicitFibrewisePhysicalReassembly20260924
open VPSP.N1AffineExplicitFibrewiseLocalMass20260924
open VPSP.N1AffineUniformNormalConstant20260924
open VPSP.N1AffineExplicitPhysicalNormalizer20260924
open VPSP.N1AffineNormalizedPhysicalCylinderExhaustion20260924
open VPSP.N1AffineExplicitFirstCoordinateGaussianMarginal20260924
open VPSP.N1AffineTangentGaussianPhysicalIntrinsicClosure20260924
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924

noncomputable section

abbrev Plane := NSRSAmbient 2

/-- The normalized probability of the literal fixed-centre cylinder is
bounded by the coefficient-free zero-fibre intrinsic budget divided by the
exact whole-plane normalizer `pi`. -/
theorem affineExplicitNormalizedPhysicalMeasure_fullCylinder_le_intrinsic
    (qIntrinsic : ℕ)
    (qPhysical : affineSheetPlaneStratum ()) (R : ℝ) (hR : 0 ≤ R)
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) :
    affineExplicitNormalizedPhysicalMeasure qPhysical
        (affineExplicitProductChart qPhysical ⁻¹'
          (affineUniformNormalWindow R ×ˢ (Set.univ : Set ℝ))) ≤
      (affineUniformNormalDeterminantConstant R *
        intrinsicMeasure qIntrinsic affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility affineSheetStratumDim
          affineSheetNSRSSkeleton.zeroFibre) /
        ENNReal.ofReal Real.pi := by
  have hwindow : MeasurableSet (affineUniformNormalWindow R) := by
    simpa only [affineUniformNormalWindow] using
      (measurableSet_Icc : MeasurableSet (Set.Icc (-R) R))
  rw [affineExplicitNormalizedPhysicalMeasure_apply_eq_raw_div_pi qPhysical _
    ((hwindow.prod MeasurableSet.univ).preimage
      (continuous_affineExplicitProductChart qPhysical).measurable)]
  gcongr
  rw [← iUnion_affineTangentGaussianPhysicalPairCell_eq_fullCylinder
    qPhysical R A hnonescape hne]
  exact lintegral_iUnion_affineTangentGaussianPhysicalPairCell_le_intrinsicMeasure
    qIntrinsic qPhysical R hR A hnonescape hne

/-- Every finite head of the literal pair-indexed physical owners obeys the
same bound, uniformly in the chosen finite set of pair indices. -/
theorem affineExplicitNormalizedPhysicalMeasure_finitePairHead_le_intrinsic
    (qIntrinsic : ℕ)
    (qPhysical : affineSheetPlaneStratum ()) (R : ℝ) (hR : 0 ≤ R)
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (head : Finset (ℕ × ℕ)) :
    affineExplicitNormalizedPhysicalMeasure qPhysical
        (⋃ p ∈ head, affineTangentGaussianPhysicalPairCell
          qPhysical R A hnonescape hne p) ≤
      (affineUniformNormalDeterminantConstant R *
        intrinsicMeasure qIntrinsic affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility affineSheetStratumDim
          affineSheetNSRSSkeleton.zeroFibre) /
        ENNReal.ofReal Real.pi := by
  calc
    affineExplicitNormalizedPhysicalMeasure qPhysical
        (⋃ p ∈ head, affineTangentGaussianPhysicalPairCell
          qPhysical R A hnonescape hne p) ≤
      affineExplicitNormalizedPhysicalMeasure qPhysical
        (affineExplicitProductChart qPhysical ⁻¹'
          (affineUniformNormalWindow R ×ˢ (Set.univ : Set ℝ))) := by
        apply MeasureTheory.measure_mono
        intro z hz
        simp only [Set.mem_iUnion] at hz
        rcases hz with ⟨p, _hpHead, hzp⟩
        rw [← iUnion_affineTangentGaussianPhysicalPairCell_eq_fullCylinder
          qPhysical R A hnonescape hne]
        exact Set.mem_iUnion.mpr ⟨p, hzp⟩
    _ ≤ _ := affineExplicitNormalizedPhysicalMeasure_fullCylinder_le_intrinsic
      qIntrinsic qPhysical R hR A hnonescape hne

/-- The exact standard-Gaussian interval probability is controlled by the
same zero-fibre intrinsic measure.  This is the cylinder estimate with the
physical probability eliminated by the proved marginal identity. -/
theorem lintegral_standardGaussian_Icc_le_intrinsic
    (qIntrinsic : ℕ)
    (qPhysical : affineSheetPlaneStratum ()) (R : ℝ) (hR : 0 ≤ R)
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) :
    (∫⁻ a in Set.Icc (-R) R,
      affineFirstCoordinateGaussianDensity a ∂volume) ≤
      (affineUniformNormalDeterminantConstant R *
        intrinsicMeasure qIntrinsic affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility affineSheetStratumDim
          affineSheetNSRSSkeleton.zeroFibre) /
        ENNReal.ofReal Real.pi := by
  rw [← affineExplicitNormalizedPhysicalMeasure_fullCylinder_eq_gaussian
    qPhysical R]
  simpa only [affineUniformNormalWindow] using
    (affineExplicitNormalizedPhysicalMeasure_fullCylinder_le_intrinsic
      qIntrinsic qPhysical R hR A hnonescape hne)

end
end VPSP.N1AffineNormalizedIntrinsicCylinderBudget20260924

#print axioms VPSP.N1AffineNormalizedIntrinsicCylinderBudget20260924.affineExplicitNormalizedPhysicalMeasure_fullCylinder_le_intrinsic
#print axioms VPSP.N1AffineNormalizedIntrinsicCylinderBudget20260924.affineExplicitNormalizedPhysicalMeasure_finitePairHead_le_intrinsic
#print axioms VPSP.N1AffineNormalizedIntrinsicCylinderBudget20260924.lintegral_standardGaussian_Icc_le_intrinsic
