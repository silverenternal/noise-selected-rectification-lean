import Research.NoiseSelectedRectification.N1AffineCoreBoundaryIntersectionNull20260926

/-!
# Countable aggregate nullity for affine core boundary removal

The per-pair boundary-removal nullity lifts to the countable pair-indexed
family.  This is only a measure-theoretic nullity handoff: it does not assert
coverage, local COV, Hausdorff/coarea transport, or a physical image identity.
-/
namespace VPSP.N1AffineCoreBoundaryCountableNull20260926

open Set MeasureTheory
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSCountableOwnershipCover
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.N1AffinePairSpecificRelativeInteriorCentres20260924
open VPSP.N1AffineCanonicalRelativeInteriorBoundaryMiddleware20260924
open VPSP.N1AffineCoreBoundaryIntersectionNull20260926

noncomputable section

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

/-- The union of all pair-indexed cross-image/core discrepancies is null when
all canonical child boundary remainders are null. -/
theorem measure_iUnion_affineAnchoredCanonicalCrossImage_diff_core_eq_zero
    (μ : Measure Plane)
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (hboundary : ∀ k,
      μ (affineCanonicalBoundaryRemainder hnonescape hne k) = 0) :
    μ (⋃ p : ℕ × ℕ,
      affineAnchoredCanonicalCrossImage A hnonescape hne p \
        affineAnchoredCanonicalCoreCrossImage A hnonescape hne p) = 0 := by
  apply measure_iUnion_null
  intro p
  exact measure_affineAnchoredCanonicalCrossImage_diff_core_eq_zero
    μ A hnonescape hne p (hboundary p.2)

end
end VPSP.N1AffineCoreBoundaryCountableNull20260926

#print axioms VPSP.N1AffineCoreBoundaryCountableNull20260926.measure_iUnion_affineAnchoredCanonicalCrossImage_diff_core_eq_zero
