import Research.NoiseSelectedRectification.N1AffineCanonicalRelativeInteriorBoundaryMiddleware20260924

/-!
# Boundary-removal nullity for affine pair cross-images

The canonical child splits into its relative-interior core and an explicit
boundary remainder.  This file records the measure-theoretic handoff needed
by a.e. reassembly: after intersecting with any old anchored slice image, the
part discarded by passing to the safe core is still contained in the same
boundary remainder and hence is null whenever that remainder is null.  No
coverage, COV, or physical-image identification is inferred.
-/
namespace VPSP.N1AffineCoreBoundaryIntersectionNull20260926

open Set MeasureTheory
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSCountableOwnershipCover
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.N1AffinePairSpecificRelativeInteriorCentres20260924
open VPSP.N1AffineCanonicalRelativeInteriorBoundaryMiddleware20260924

noncomputable section

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

/-- The part of a pair cross-image removed by restricting to the
relative-interior core lies in the canonical boundary remainder. -/
theorem affineAnchoredCanonicalCrossImage_diff_core_subset_boundary
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (p : ℕ × ℕ) :
    affineAnchoredCanonicalCrossImage A hnonescape hne p \
        affineAnchoredCanonicalCoreCrossImage A hnonescape hne p ⊆
      affineCanonicalBoundaryRemainder hnonescape hne p.2 := by
  intro x hx
  have hsplit :=
    affineAnchoredCanonicalCrossImage_eq_core_union_boundary
      A hnonescape hne p
  have hxcross : x ∈ affineAnchoredCanonicalCrossImage A hnonescape hne p := hx.1
  have hnotcore : x ∉ affineAnchoredCanonicalCoreCrossImage A hnonescape hne p := by
    exact fun h => hx.2 h
  rw [hsplit] at hxcross
  rcases hxcross with hcore | hboundary
  · exact False.elim (hnotcore hcore)
  · exact hboundary.2

/-- If the canonical boundary remainder is null for a measure, then the
cross-image/core discrepancy is null for that same measure. -/
theorem measure_affineAnchoredCanonicalCrossImage_diff_core_eq_zero
    (μ : Measure Plane)
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (p : ℕ × ℕ)
    (hboundary : μ (affineCanonicalBoundaryRemainder hnonescape hne p.2) = 0) :
    μ (affineAnchoredCanonicalCrossImage A hnonescape hne p \
        affineAnchoredCanonicalCoreCrossImage A hnonescape hne p) = 0 := by
  exact measure_mono_null
    (affineAnchoredCanonicalCrossImage_diff_core_subset_boundary
      A hnonescape hne p)
    hboundary

end
end VPSP.N1AffineCoreBoundaryIntersectionNull20260926

#print axioms VPSP.N1AffineCoreBoundaryIntersectionNull20260926.affineAnchoredCanonicalCrossImage_diff_core_subset_boundary
#print axioms VPSP.N1AffineCoreBoundaryIntersectionNull20260926.measure_affineAnchoredCanonicalCrossImage_diff_core_eq_zero
