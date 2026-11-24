import Research.NoiseSelectedRectification.G1_2AffineSheetContinuousFloorAllocation20260924
import Research.NoiseSelectedRectification.G1_2AnchoredCanonicalJointRefinementAlgebra20260924


/-!
# Affine continuous anchored/canonical joint-refinement interface

This is the project-specific connection between the concrete affine continuous
anchored allocation and the generic joint-refinement algebra.  A canonical
family is an explicit Borel, pairwise-disjoint, image-covering input.  The
result produces Borel tangent cross-cells and reassembles each *individual*
anchored tangent cell.  Tangent spaces vary with the anchored index, so no
spurious global disjoint union across those different tangent domains is
asserted.

It does not construct the canonical family, establish canonical nonescape or
an anchored/canonical bridge, or transport area to `sliceCharge`.
-/

namespace VPSP.G1_2AffineContinuousJointRefinementInterface20260924

open Set Topology MeasureTheory
open scoped ENNReal BigOperators
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2ActualTangentSliceArea
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G1_2AnchoredCanonicalJointRefinementAlgebra20260924
open VPSP.G2_2AffineSheetSkeleton20260923

noncomputable section

abbrev Plane := NSRSAmbient 2

/-- The canonical `(i,k)` cross-cell in the tangent domain of affine anchored
child `i`. -/
def affineJointCell
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (canonical : ℕ → Set Plane) (i k : ℕ) :
    Set ((fderiv ℝ
      (derivativeRangeResidual affineSheetNSRSSkeleton.forward
        (A.allocation.anchored.center i : Plane))
      (A.allocation.anchored.center i : Plane)).toLinearMap.ker) :=
  A.allocation.anchored.tangentCell i ∩
    (actualZeroSlice affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      (A.allocation.anchored.center i : Plane)) ⁻¹' canonical k

/-- Borel canonical targets give Borel cross-cells because the affine producer
retains continuity on the exact returned tangent cell. -/
theorem measurableSet_affineJointCell
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (canonical : ℕ → Set Plane)
    (hcanonical : ∀ k, MeasurableSet (canonical k)) (i k : ℕ) :
    MeasurableSet (affineJointCell A canonical i k) := by
  exact VPSP.G1_2AnchoredSliceAllocationContinuity20260924.tangent_inter_preimage_measurable
    affineSheetNSRSSkeleton affineSheetNSRSSkeleton_hasCleanStratumCompatibility
    A canonical hcanonical i k

/-- With explicit canonical image coverage, the Borel cross-cells of one
anchored affine child reassemble exactly to its original tangent cell. -/
theorem iUnion_affineJointCell_eq_tangentCell
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (canonical : ℕ → Set Plane) (i : ℕ)
    (hcover : A.allocation.anchored.tangentCell i ⊆
      (actualZeroSlice affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        (A.allocation.anchored.center i : Plane)) ⁻¹' (⋃ k, canonical k)) :
    (⋃ k, affineJointCell A canonical i k) = A.allocation.anchored.tangentCell i := by
  rw [show (⋃ k, affineJointCell A canonical i k) =
      A.allocation.anchored.tangentCell i ∩
        (actualZeroSlice affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility
          (A.allocation.anchored.center i : Plane)) ⁻¹' (⋃ k, canonical k) by
    ext t
    simp [affineJointCell, exists_and_left]]
  exact inter_eq_left.mpr hcover

/-- If canonical cells are Borel and pairwise disjoint, the measure of the
covered portion of each affine tangent child is the countable sum of its
cross-cell measures.  This has one measure on one fixed tangent domain. -/
theorem measure_iUnion_affineJointCell
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (canonical : ℕ → Set Plane)
    (hcanonical : ∀ k, MeasurableSet (canonical k))
    (hdisjoint : Pairwise (Function.onFun Disjoint canonical))
    (i : ℕ)
    (μ : Measure ((fderiv ℝ
      (derivativeRangeResidual affineSheetNSRSSkeleton.forward
        (A.allocation.anchored.center i : Plane))
      (A.allocation.anchored.center i : Plane)).toLinearMap.ker)) :
    μ (A.allocation.anchored.tangentCell i ∩
      (actualZeroSlice affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        (A.allocation.anchored.center i : Plane)) ⁻¹' (⋃ k, canonical k)) =
      ∑' k, μ (affineJointCell A canonical i k) := by
  rw [← show (⋃ k, affineJointCell A canonical i k) =
      A.allocation.anchored.tangentCell i ∩
        (actualZeroSlice affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility
          (A.allocation.anchored.center i : Plane)) ⁻¹' (⋃ k, canonical k) by
    ext t
    simp [affineJointCell, exists_and_left]]
  apply measure_iUnion
  · intro k l hkl
    exact (Disjoint.preimage
      (actualZeroSlice affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        (A.allocation.anchored.center i : Plane))
      (hdisjoint hkl)).mono inter_subset_right inter_subset_right
  · exact measurableSet_affineJointCell A canonical hcanonical i

/-- Under the same explicit coverage premise, the cross-cell measure sum is
exactly the original tangent-cell measure. -/
theorem measure_iUnion_affineJointCell_eq_measure_tangentCell
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (canonical : ℕ → Set Plane)
    (hcanonical : ∀ k, MeasurableSet (canonical k))
    (hdisjoint : Pairwise (Function.onFun Disjoint canonical))
    (i : ℕ)
    (μ : Measure ((fderiv ℝ
      (derivativeRangeResidual affineSheetNSRSSkeleton.forward
        (A.allocation.anchored.center i : Plane))
      (A.allocation.anchored.center i : Plane)).toLinearMap.ker))
    (hcover : A.allocation.anchored.tangentCell i ⊆
      (actualZeroSlice affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        (A.allocation.anchored.center i : Plane)) ⁻¹' (⋃ k, canonical k)) :
    μ (A.allocation.anchored.tangentCell i) =
      ∑' k, μ (affineJointCell A canonical i k) := by
  rw [← iUnion_affineJointCell_eq_tangentCell A canonical i hcover]
  exact measure_iUnion (fun k l hkl =>
    (Disjoint.preimage
      (actualZeroSlice affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        (A.allocation.anchored.center i : Plane))
      (hdisjoint hkl)).mono inter_subset_right inter_subset_right)
    (measurableSet_affineJointCell A canonical hcanonical i)

end
end VPSP.G1_2AffineContinuousJointRefinementInterface20260924

#print axioms VPSP.G1_2AffineContinuousJointRefinementInterface20260924.measurableSet_affineJointCell
#print axioms VPSP.G1_2AffineContinuousJointRefinementInterface20260924.iUnion_affineJointCell_eq_tangentCell
#print axioms VPSP.G1_2AffineContinuousJointRefinementInterface20260924.measure_iUnion_affineJointCell_eq_measure_tangentCell
