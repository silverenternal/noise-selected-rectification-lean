import Research.NoiseSelectedRectification.N1AffineCanonicalRelativeInteriorBoundaryMiddleware20260924

/-!
# Safe-core inclusion in the literal affine child

The relative-interior core is the part of a canonical child retained after
removing the closure of earlier sources.  The decomposition theorem already
identifies the complementary boundary remainder; this file exposes the
subset relation as a direct consumer-facing lemma.  It is useful when a local
core certificate has to be fed to a child-indexed allocation API.
-/
namespace VPSP.N1AffineCoreChildSubset20260926

open Filter Set Topology MeasureTheory
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSCountableOwnershipCover
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G1_2AffineJointCanonicalChildBridge20260924
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.N1AffineCanonicalRelativeInteriorBoundaryMiddleware20260924
open VPSP.N1AffinePairSpecificRelativeInteriorCentres20260924

noncomputable section

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

/-- Every point of the relative-interior core belongs to the corresponding
literal canonical child.  This is set-theoretic bookkeeping only; no coverage
or boundary-null assertion is involved. -/
theorem affineCanonicalRelativeInteriorCore_subset_affineCanonicalChild
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (k : ℕ) :
    affineCanonicalRelativeInteriorCore hnonescape hne k ⊆
      affineCanonicalChild hnonescape hne k := by
  intro x hx
  rw [affineCanonicalChild_eq_relativeInteriorCore_union_boundaryRemainder]
  exact Or.inl hx

/-- The safe core cross-image is contained in the corresponding anchored
canonical cross-image. -/
theorem affineAnchoredCanonicalCoreCrossImage_subset_affineAnchoredCanonicalCrossImage
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (p : ℕ × ℕ) :
    affineAnchoredCanonicalCoreCrossImage A hnonescape hne p ⊆
      affineAnchoredCanonicalCrossImage A hnonescape hne p := by
  intro x hx
  exact ⟨hx.1, affineCanonicalRelativeInteriorCore_subset_affineCanonicalChild
    hnonescape hne p.2 hx.2⟩

end
end VPSP.N1AffineCoreChildSubset20260926

#print axioms VPSP.N1AffineCoreChildSubset20260926.affineCanonicalRelativeInteriorCore_subset_affineCanonicalChild
#print axioms VPSP.N1AffineCoreChildSubset20260926.affineAnchoredCanonicalCoreCrossImage_subset_affineAnchoredCanonicalCrossImage
