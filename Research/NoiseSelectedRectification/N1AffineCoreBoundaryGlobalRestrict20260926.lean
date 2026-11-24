import Research.NoiseSelectedRectification.N1AffineCoreBoundaryGlobalUnionNull20260926

/-!
# Restricted-measure handoff for global affine core reassembly

The global canonical cross-image union and its safe-core union differ only on
an explicitly boundary-null set.  This file records the corresponding
restricted-measure equality, which is the exact source-measure interface used
by later COV and density reassembly.  It makes no coverage, COV, Hausdorff,
or physical-transport claim.
-/
namespace VPSP.N1AffineCoreBoundaryGlobalRestrict20260926

open Set MeasureTheory
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSCountableOwnershipCover
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.N1AffinePairSpecificRelativeInteriorCentres20260924
open VPSP.N1AffineCanonicalRelativeInteriorBoundaryMiddleware20260924
open VPSP.N1AffineCoreBoundaryGlobalUnionNull20260926

noncomputable section

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

/-- Boundary-null global unions induce equal restricted source measures. -/
theorem restrict_affineAnchoredCanonicalCrossImage_iUnion_eq_core_iUnion
    (μ : Measure Plane)
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (hboundary : ∀ k,
      μ (affineCanonicalBoundaryRemainder hnonescape hne k) = 0) :
    μ.restrict (⋃ p : ℕ × ℕ,
      affineAnchoredCanonicalCrossImage A hnonescape hne p) =
      μ.restrict (⋃ p : ℕ × ℕ,
      affineAnchoredCanonicalCoreCrossImage A hnonescape hne p) := by
  apply Measure.restrict_congr_set
  exact
    VPSP.N1AffineCoreBoundaryGlobalUnionNull20260926.ae_eq_affineAnchoredCanonicalCrossImage_iUnion_affineAnchoredCanonicalCoreCrossImage_iUnion
      μ A hnonescape hne hboundary

end
end VPSP.N1AffineCoreBoundaryGlobalRestrict20260926

#print axioms VPSP.N1AffineCoreBoundaryGlobalRestrict20260926.restrict_affineAnchoredCanonicalCrossImage_iUnion_eq_core_iUnion
