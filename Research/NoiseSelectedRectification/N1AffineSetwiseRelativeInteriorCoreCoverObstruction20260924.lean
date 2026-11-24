import Research.NoiseSelectedRectification.N1AffineCanonicalRelativeInteriorBoundaryMiddleware20260924

/-!
# Boundary obstruction to a setwise relative-interior-core atlas

The canonical children are pairwise disjoint and each relative-interior core
is contained in its own child.  Consequently, a point in the explicit
boundary remainder of child `k` cannot be rescued by the core of another
child.  If any boundary remainder is nonempty, the union of all safe cores is
strictly smaller than the zero fibre.

This isolates the earliest setwise obstruction in the current affine caller.
The global affine coordinate and the label-zero first-cell producer construct
valid positive-radius local cells, but they do not remove a boundary point
created by least-index disjointification of the independent canonical open
sources.  Such a point can only be handled by a boundary-null/a.e. assembly,
or by changing the canonical allocation itself.
-/

namespace VPSP.N1AffineSetwiseRelativeInteriorCoreCoverObstruction20260924

open Set
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G1_2AffineJointCanonicalChildBridge20260924
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineCommonWindowRetainedAllocation20260924
open VPSP.G2_2AffineRetainedRadiusAreaCertificate20260924
open VPSP.G2_2AffineSelectedSquareAreaBallShrink20260924
open VPSP.G2_2AffineSelectedSquareRawFrozenCOV20260924
open VPSP.G2_2AffineSameCrossImageAreaCertificate20260924
open VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924
open VPSP.N1AffinePairSpecificRelativeInteriorCentres20260924
open VPSP.N1AffineCanonicalRelativeInteriorBoundaryMiddleware20260924

noncomputable section

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

/-- A nonempty literal boundary remainder prevents the safe relative-interior
cores from covering the zero fibre setwise.  Pairwise disjointness of the
canonical children is what rules out reassignment to a different core. -/
theorem iUnion_relativeInteriorCore_ne_zeroFibre_of_boundary_nonempty
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (k : ℕ)
    (hboundary :
      (affineCanonicalBoundaryRemainder hnonescape hne k).Nonempty) :
    (⋃ j, affineCanonicalRelativeInteriorCore hnonescape hne j) ≠
      affineSheetNSRSSkeleton.zeroFibre := by
  rintro hcover
  rcases hboundary with ⟨x, hxboundary⟩
  have hxzero : x ∈ affineSheetNSRSSkeleton.zeroFibre := hxboundary.2
  have hxunion : x ∈ ⋃ j, affineCanonicalRelativeInteriorCore hnonescape hne j := by
    rw [hcover]
    exact hxzero
  rcases Set.mem_iUnion.mp hxunion with ⟨j, hxcore⟩
  have hxchildK : x ∈ affineCanonicalChild hnonescape hne k := by
    rw [affineCanonicalChild_eq_relativeInteriorCore_union_boundaryRemainder]
    exact Or.inr hxboundary
  have hxchildJ : x ∈ affineCanonicalChild hnonescape hne j := by
    rw [affineCanonicalChild_eq_relativeInteriorCore_union_boundaryRemainder]
    exact Or.inl hxcore
  by_cases hjk : j = k
  · subst j
    exact hxcore.1.2 hxboundary.1.1.2
  · exact Set.disjoint_left.mp
      (pairwiseDisjoint_nearLevelCanonicalAllocatedStratumSlice
        affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        affineSheetNSRSSkeleton_hasLocalStratumOwnership
        hnonescape hne hjk) hxchildJ hxchildK

/-- Therefore no pair-indexed candidate family lying termwise in the safe
core named by its second index can cover the zero fibre when a literal
boundary remainder is present.  Adding an independent first index cannot
repair the missing boundary. -/
theorem no_setwise_pairCandidate_cover_of_boundary_nonempty
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (k : ℕ)
    (hboundary :
      (affineCanonicalBoundaryRemainder hnonescape hne k).Nonempty)
    (candidate : (ℕ × ℕ) → Set Plane)
    (hcandidate : ∀ p, candidate p ⊆
      affineCanonicalRelativeInteriorCore hnonescape hne p.2) :
    (⋃ p, candidate p) ≠ affineSheetNSRSSkeleton.zeroFibre := by
  intro hcover
  apply iUnion_relativeInteriorCore_ne_zeroFibre_of_boundary_nonempty
    hnonescape hne k hboundary
  apply Set.Subset.antisymm
  · intro x hx
    rcases Set.mem_iUnion.mp hx with ⟨j, hxj⟩
    exact hxj.2
  · intro x hx
    rw [← hcover] at hx
    rcases Set.mem_iUnion.mp hx with ⟨p, hxp⟩
    exact Set.mem_iUnion.mpr ⟨p.2, hcandidate p hxp⟩

/-- Minimal all-child replacement for the current label-zero aligned cell.
It retains the external pair, the relative-interior witness in the shared
allocation, and the rebuilt label-zero local square whose area certificate
names the same literal external child `p.2`. -/
structure AffinePairAlignedNormalTubeCell
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (p : ℕ × ℕ) (q : ℕ) where
  relativeCentre : AffinePairRelativeInteriorCentre A hnonescape hne p
  R : AffineCommonWindowRetainedAllocation q
  centre_eq : R.A.allocation.anchored.center 0 = relativeCentre.center
  covRadius : ℝ
  covShift : ℝ
  squareRadius : ℝ
  window : AffineSelectedSquareCommonCertifiedWindow R.A 0
    (R.commonInverseWindow 0)
    (Classical.choice (exists_affineAnchoredCertifiedAreaWindow R.A 0))
    covRadius covShift squareRadius
  areaCertificate : AffineSameCrossImageAreaCertificate R.A hnonescape hne
    (affineSquareAmbientPullback
      (affineSheetGlobalProductCoordinate
        (R.A.allocation.anchored.center 0 : Plane)) squareRadius) 0 p.2

/-- The existing pair-specific localization theorem already produces the
generalized all-child local object.  The remaining work is to formulate its
live-COV consumer and then assemble only the boundary-safe/a.e. family. -/
theorem AffinePairRelativeInteriorCentre.exists_pairAlignedNormalTubeCell
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty} {p : ℕ × ℕ}
    (C : AffinePairRelativeInteriorCentre A hnonescape hne p) (q : ℕ) :
    Nonempty (AffinePairAlignedNormalTubeCell A hnonescape hne p q) := by
  rcases C.exists_pairSpecific_localIncidence q with
    ⟨R, hcentre, r, c, delta, H, harea⟩
  exact ⟨{
    relativeCentre := C
    R := R
    centre_eq := hcentre
    covRadius := r
    covShift := c
    squareRadius := delta
    window := H
    areaCertificate := harea }⟩

end
end VPSP.N1AffineSetwiseRelativeInteriorCoreCoverObstruction20260924

#print axioms VPSP.N1AffineSetwiseRelativeInteriorCoreCoverObstruction20260924.iUnion_relativeInteriorCore_ne_zeroFibre_of_boundary_nonempty
#print axioms VPSP.N1AffineSetwiseRelativeInteriorCoreCoverObstruction20260924.no_setwise_pairCandidate_cover_of_boundary_nonempty
#print axioms VPSP.N1AffineSetwiseRelativeInteriorCoreCoverObstruction20260924.AffinePairRelativeInteriorCentre.exists_pairAlignedNormalTubeCell
