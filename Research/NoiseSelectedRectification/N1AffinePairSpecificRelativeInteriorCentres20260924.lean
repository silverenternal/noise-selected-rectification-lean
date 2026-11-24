import Research.NoiseSelectedRectification.N1AffinePairIndexedC1CoverAwareRepartition20260924
import Research.NoiseSelectedRectification.G2_2AffineLabelZeroCanonicalChildLocalization20260924

/-!
# Pair-specific relative-interior centres for the affine C1 cover

The old anchored centre of row `i` cannot be locally incident to every
canonical child `k`.  The correct index set is therefore the subtype of
pairs for which the old anchored slice image meets child `k` at a point
where that child is a relative neighbourhood in the zero fibre.

This file makes that strengthened index explicit.  Mere nonemptiness of the
cross-image is deliberately kept separate: it chooses a point in the child,
but does not make the child a relative neighbourhood there.  A one-point
real example proves that the missing implication is false.

`PairSpecificAffineC1CandidateAtlas` is the minimal additional geometric
producer needed by the already proved cover-aware repartition.  Inactive
pairs have empty candidates.  Every nonempty candidate consequently carries
a genuinely pair-indexed centre and local child incidence; exact coverage is
an independent field, rather than being inferred from local shrinking.
-/

namespace VPSP.N1AffinePairSpecificRelativeInteriorCentres20260924

open Filter Set Topology MeasureTheory
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelFrozenGramInterface VPSP.P2ActualTangentSliceArea
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G1_2AffineJointCanonicalChildBridge20260924
open VPSP.G1_2AffineSheetAnchoredAllocation20260923
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.N1AffinePairIndexedC1CoverAwareRepartition20260924

noncomputable section

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

/-- The literal old anchored slice image belonging to row `i`. -/
def affineAnchoredSliceImage
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (i : ℕ) : Set Plane :=
  actualZeroSlice affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      (A.allocation.anchored.center i : Plane) ''
    A.allocation.anchored.tangentCell i

/-- The exact old-row/new-child cross-image.  Nonemptiness of this set is
the natural weak notion of an effective pair. -/
def affineAnchoredCanonicalCrossImage
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (p : ℕ × ℕ) : Set Plane :=
  affineAnchoredSliceImage A p.1 ∩ affineCanonicalChild hnonescape hne p.2

/-- The strengthened datum actually consumed by local incidence: the centre
lies in the old anchored row, while its named child is a relative
neighbourhood at that same point. -/
structure AffinePairRelativeInteriorCentre
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (p : ℕ × ℕ) where
  center : affineSheetNSRSSkeleton.zeroFibre
  center_mem_anchoredSliceImage : (center : Plane) ∈ affineAnchoredSliceImage A p.1
  child_mem_nhdsWithin : affineCanonicalChild hnonescape hne p.2 ∈
    nhdsWithin (center : Plane) affineSheetNSRSSkeleton.zeroFibre

/-- A relative-interior centre is in its named child, hence in the literal
cross-image. -/
theorem AffinePairRelativeInteriorCentre.center_mem_crossImage
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty} {p : ℕ × ℕ}
    (C : AffinePairRelativeInteriorCentre A hnonescape hne p) :
    (C.center : Plane) ∈ affineAnchoredCanonicalCrossImage A hnonescape hne p := by
  refine ⟨C.center_mem_anchoredSliceImage, ?_⟩
  exact mem_of_mem_nhdsWithin C.center.property C.child_mem_nhdsWithin

/-- The genuine effective index type.  It excludes empty cross-pairs and
boundary-only intersections without demanding a centre for either. -/
abbrev AffineRelativeInteriorPairIndex
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) :=
  {p : ℕ × ℕ // Nonempty (AffinePairRelativeInteriorCentre A hnonescape hne p)}

/-- Canonical choice of a centre only after the strengthened effective-index
witness has been supplied. -/
noncomputable def affineRelativeInteriorPairCentre
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    (p : AffineRelativeInteriorPairIndex A hnonescape hne) :
    AffinePairRelativeInteriorCentre A hnonescape hne p.1 :=
  Classical.choice p.2

/-- A strengthened effective pair produces a selected square at its own
centre and with its own canonical child index.  The internal anchored label
is zero because the retained allocation is rebuilt around `C.center`; the
external child label remains the literal `p.2`. -/
theorem AffinePairRelativeInteriorCentre.exists_pairSpecific_localIncidence
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty} {p : ℕ × ℕ}
    (C : AffinePairRelativeInteriorCentre A hnonescape hne p) (q : ℕ) :
    ∃ R : VPSP.G2_2AffineCommonWindowRetainedAllocation20260924.AffineCommonWindowRetainedAllocation q,
      R.A.allocation.anchored.center 0 = C.center ∧
      ∃ r c δ : ℝ,
        VPSP.G2_2AffineSelectedSquareAreaBallShrink20260924.AffineSelectedSquareCommonCertifiedWindow
            R.A 0 (R.commonInverseWindow 0)
            (Classical.choice
              (VPSP.G2_2AffineRetainedRadiusAreaCertificate20260924.exists_affineAnchoredCertifiedAreaWindow
                R.A 0)) r c δ ∧
          VPSP.G2_2AffineSameCrossImageAreaCertificate20260924.AffineSameCrossImageAreaCertificate
            R.A hnonescape affineSheet_zeroFibre_nonempty
            (VPSP.G2_2AffineSelectedSquareRawFrozenCOV20260924.affineSquareAmbientPullback
              (VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924.affineSheetGlobalProductCoordinate
                (R.A.allocation.anchored.center 0 : Plane)) δ) 0 p.2 := by
  obtain ⟨R, hcenter⟩ :=
    VPSP.G2_2AffineCanonicalFirstChildNeighborhood20260924.exists_affineCommonWindowRetainedAllocation_center_zero
      q C.center
  have hlocal : affineCanonicalChild hnonescape affineSheet_zeroFibre_nonempty p.2 ∈
      nhdsWithin (R.A.allocation.anchored.center 0 : Plane)
        affineSheetNSRSSkeleton.zeroFibre := by
    rw [hcenter]
    exact C.child_mem_nhdsWithin
  obtain ⟨r, c, δ, H, harea⟩ :=
    VPSP.G2_2AffineRetainedAllocationAreaClosure20260924.AffineCommonWindowRetainedAllocation.exists_labelZero_areaCertificate
      R hnonescape p.2 hlocal
  exact ⟨R, hcenter, r, c, δ, H, harea⟩

/-- Nonempty intersection does not imply the relative-interior condition,
even when the ambient zero fibre is all of `ℝ`. -/
theorem nonempty_crossImage_does_not_imply_relativeInterior :
    ({0} : Set ℝ).Nonempty ∧
      ¬ ∃ x : ℝ, x ∈ ({0} : Set ℝ) ∧
        ({0} : Set ℝ) ∈ nhdsWithin x (Set.univ : Set ℝ) := by
  constructor
  · exact ⟨0, rfl⟩
  · rintro ⟨x, hx, hlocal⟩
    have hx0 : x = 0 := by simpa only [Set.mem_singleton_iff] using hx
    subst x
    rw [nhdsWithin_univ] at hlocal
    rcases Metric.mem_nhds_iff.mp hlocal with ⟨ε, hε, hball⟩
    have hhalf : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
      linarith
    have hz := hball hhalf
    simp only [Set.mem_singleton_iff] at hz
    linarith

/-- Minimal geometric enhancement for a concrete pair-indexed C1 candidate
cover.  The candidates may overlap; least-index ownership is applied only
after this structure has supplied exact coverage.  `LocalCOV p` can package
the selected-square incidence, inverse agreement and C1 payload at the
centre selected for the same literal pair `p`. -/
structure PairSpecificAffineC1CandidateAtlas
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (target : Set Plane)
    (LocalCOV : (ℕ × ℕ) → Set Plane → Prop) where
  candidate : (ℕ × ℕ) → Set Plane
  candidate_measurable : ∀ p, MeasurableSet (candidate p)
  candidate_empty_of_no_relativeInterior : ∀ p,
    ¬ Nonempty (AffinePairRelativeInteriorCentre A hnonescape hne p) →
      candidate p = ∅
  candidate_cover : (⋃ p, candidate p) = target
  candidate_localCOV : ∀ p, LocalCOV p (candidate p)
  localCOV_of_measurable_subset : ∀ p (S : Set Plane),
    MeasurableSet S → S ⊆ candidate p → LocalCOV p (candidate p) → LocalCOV p S

/-- Every point covered by the atlas is covered by a genuinely active pair;
empty or boundary-only pairs cannot silently contribute. -/
theorem PairSpecificAffineC1CandidateAtlas.exists_active_pair_of_mem
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    {target : Set Plane} {LocalCOV : (ℕ × ℕ) → Set Plane → Prop}
    (G : PairSpecificAffineC1CandidateAtlas A hnonescape hne target LocalCOV)
    {x : Plane} (hx : x ∈ target) :
    ∃ p : ℕ × ℕ,
      Nonempty (AffinePairRelativeInteriorCentre A hnonescape hne p) ∧
      x ∈ G.candidate p := by
  rw [← G.candidate_cover] at hx
  rcases Set.mem_iUnion.mp hx with ⟨p, hp⟩
  refine ⟨p, ?_, hp⟩
  by_contra hinactive
  rw [G.candidate_empty_of_no_relativeInterior p hinactive] at hp
  exact hp

/-- Forget only the affine provenance, retaining the exact candidate cover
consumed by least-index ownership. -/
def PairSpecificAffineC1CandidateAtlas.toCandidateCover
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    {target : Set Plane} {LocalCOV : (ℕ × ℕ) → Set Plane → Prop}
    (G : PairSpecificAffineC1CandidateAtlas A hnonescape hne target LocalCOV) :
    PairIndexedC1CandidateCover Plane target LocalCOV where
  candidate := G.candidate
  candidate_measurable := G.candidate_measurable
  candidate_cover := G.candidate_cover
  candidate_localCOV := G.candidate_localCOV
  localCOV_of_measurable_subset := G.localCOV_of_measurable_subset

/-- Final static handoff: a pair-specific affine atlas gives the concrete
pair-indexed owned C1 cover used by countable assembly. -/
def PairSpecificAffineC1CandidateAtlas.toOwnedCover
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    {target : Set Plane} {LocalCOV : (ℕ × ℕ) → Set Plane → Prop}
    (G : PairSpecificAffineC1CandidateAtlas A hnonescape hne target LocalCOV) :
    PairIndexedC1OwnedCover Plane target LocalCOV :=
  G.toCandidateCover.toOwnedCover

end
end VPSP.N1AffinePairSpecificRelativeInteriorCentres20260924

#print axioms VPSP.N1AffinePairSpecificRelativeInteriorCentres20260924.AffinePairRelativeInteriorCentre.center_mem_crossImage
#print axioms VPSP.N1AffinePairSpecificRelativeInteriorCentres20260924.AffinePairRelativeInteriorCentre.exists_pairSpecific_localIncidence
#print axioms VPSP.N1AffinePairSpecificRelativeInteriorCentres20260924.nonempty_crossImage_does_not_imply_relativeInterior
#print axioms VPSP.N1AffinePairSpecificRelativeInteriorCentres20260924.PairSpecificAffineC1CandidateAtlas.exists_active_pair_of_mem
#print axioms VPSP.N1AffinePairSpecificRelativeInteriorCentres20260924.PairSpecificAffineC1CandidateAtlas.toOwnedCover
