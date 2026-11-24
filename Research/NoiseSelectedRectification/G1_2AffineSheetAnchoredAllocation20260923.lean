import Research.NoiseSelectedRectification.G1_2ZeroFibreAnchoredSliceAllocation20260923
import Research.NoiseSelectedRectification.G2_2AffineSheetSkeleton20260923

/-!
# Anchored zero-fibre allocation for the concrete affine sheet

This module instantiates the strengthened G1-2 *zero-fibre* allocation
interface on the literal Euclidean affine sheet.  The normal rank is proved
constant from the displayed constant derivative, and the resulting allocation
has an exact actual-zero-slice image for every disjoint owned base cell.

It remains deliberately a zero-fibre allocation.  It does not identify these
ambient cells with the canonical near-level allocation or construct normal
tubes.
-/

namespace VPSP.G1_2AffineSheetAnchoredAllocation20260923

open MeasureTheory Set
open scoped ENNReal BigOperators
open VPSP.G1_2ZeroFibreAnchoredSliceAllocation20260923
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSPhysicalBaseIncidence
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2AffineSheetGeometry
open VPSP.P1RectangularNormalGram VPSP.P2ActualTangentSliceArea
open VPSP.P2ActualInverseTangentJacobian VPSP.P2NSRSEuclideanProductCoordinate

noncomputable section

abbrev Plane := NSRSAmbient 2

/-- The literal affine sheet has a point on its derived zero fibre. -/
theorem affineSheet_zeroFibre_nonempty : affineSheetNSRSSkeleton.zeroFibre.Nonempty := by
  refine ⟨pairToPlane (0, 0), ?_⟩
  rw [affineSheetNSRSSkeleton_zeroFibre]
  change (planeToPair (pairToPlane (0, 0))).2 = 0
  rw [planeToPair_pairToPlane]

/-- Constancy of the actual derivative gives constancy of the normal rank on
all ambient points, hence in particular on the literal zero fibre. -/
theorem affineSheet_normalRank_eq_at_origin (z : Plane) :
    affineSheetNSRSSkeleton.normalRank z =
      affineSheetNSRSSkeleton.normalRank (pairToPlane (0, 0)) := by
  unfold NSRSFibreSkeleton.normalRank
  change Module.finrank ℝ (fderiv ℝ affineSheetPlaneForward z).toLinearMap.range =
    Module.finrank ℝ (fderiv ℝ affineSheetPlaneForward (pairToPlane (0, 0))).toLinearMap.range
  rw [fderiv_affineSheetPlaneForward, fderiv_affineSheetPlaneForward]

/-- The affine sheet has literal normal rank one at every ambient point. -/
theorem affineSheet_normalRank_eq_one (z : Plane) :
    affineSheetNSRSSkeleton.normalRank z = 1 := by
  unfold NSRSFibreSkeleton.normalRank
  change Module.finrank ℝ (fderiv ℝ affineSheetPlaneForward z).toLinearMap.range = 1
  rw [fderiv_affineSheetPlaneForward, affineSheetPlaneForwardLinear_range_eq_top, finrank_top]
  exact finrank_euclideanSpace.trans (by rfl)

/-- Concrete affine-sheet realization of the anchored allocation.  Each
allocated physical base is exactly the image of its actual zero-slice tangent
cell; this is a derived equality, not an allocation hypothesis left to a
caller. -/
theorem exists_affineSheet_zeroFibreAnchoredSliceAllocation :
    ∃ A : ZeroFibreAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility,
      ∃ n : ℕ,
      Measure.euclideanHausdorffMeasure n affineSheetNSRSSkeleton.zeroFibre = ∑' i,
        ∫⁻ t in A.tangentCell i, ENNReal.ofReal
          (normalGramFactor (actualTangentMap affineSheetNSRSSkeleton
            affineSheetNSRSSkeleton_hasCleanStratumCompatibility
            (A.center i : Plane)
            ((euclideanRankSelectedProductCoordinate affineSheetNSRSSkeleton.forward
              (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
              (A.center i : Plane) (A.center i : Plane)).fst, t))) ∂
          (Measure.euclideanHausdorffMeasure n) := by
  apply exists_zeroFibreAnchoredSliceAllocation_of_common_normalRank
    affineSheetNSRSSkeleton affineSheetNSRSSkeleton_hasCleanStratumCompatibility
    affineSheetNSRSSkeleton_hasLocalStratumOwnership affineSheet_zeroFibre_nonempty
    (affineSheetNSRSSkeleton.normalRank (pairToPlane (0, 0)))
  intro z
  exact affineSheet_normalRank_eq_at_origin z

/-- The instantiated allocation exports the exact slice-image identity for
its physical base cells. -/
theorem exists_affineSheet_allocation_with_exact_slice_images :
    ∃ A : ZeroFibreAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility,
      ∀ i, canonicalOwnedPhysicalBase affineSheetNSRSSkeleton (A.ambientCell i) =
        actualZeroSlice affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility (A.center i : Plane) ''
            A.tangentCell i := by
  obtain ⟨A, n, harea⟩ := exists_affineSheet_zeroFibreAnchoredSliceAllocation
  exact ⟨A, fun i => canonicalOwnedPhysicalBase_eq_slice_image
    affineSheetNSRSSkeleton affineSheetNSRSSkeleton_hasCleanStratumCompatibility A i⟩

end
end VPSP.G1_2AffineSheetAnchoredAllocation20260923

#print axioms VPSP.G1_2AffineSheetAnchoredAllocation20260923.affineSheet_zeroFibre_nonempty
#print axioms VPSP.G1_2AffineSheetAnchoredAllocation20260923.affineSheet_normalRank_eq_at_origin
#print axioms VPSP.G1_2AffineSheetAnchoredAllocation20260923.affineSheet_normalRank_eq_one
#print axioms VPSP.G1_2AffineSheetAnchoredAllocation20260923.exists_affineSheet_zeroFibreAnchoredSliceAllocation
#print axioms VPSP.G1_2AffineSheetAnchoredAllocation20260923.exists_affineSheet_allocation_with_exact_slice_images
