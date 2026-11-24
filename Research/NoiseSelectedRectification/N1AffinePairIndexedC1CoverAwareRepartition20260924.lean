import Research.NoiseSelectedRectification.N1AffineCountableC1RefinementCoverObstruction20260924
import Research.NoiseSelectedRectification.P2NSRSCountableOwnershipCover
import Research.NoiseSelectedRectification.G1_2AffineJointCanonicalChildBridge20260924

/-!
# Pair-indexed cover-aware C1 repartition

The half-radius obstruction applies when one first fixes disjoint parents and
then replaces each parent by one proper subset.  The viable order is the
opposite: first construct a countable pair-indexed family of C1 candidate
domains which covers the target, then assign every point to the first
candidate containing it.

This module implements that second, set-theoretic step with the repository's
literal `disjointifyCover`.  Pair encoding by `Nat.pair` loses no cell.  The
resulting owners are measurable, pairwise disjoint, cover exactly the same
target, remain inside their own C1 candidate, and inherit every local COV
predicate which is stable under measurable restriction.

The module deliberately does not assert that the current fixed-label
`AffineC1AlignedFirstNormalTubeCell` supplies the candidate family.  The
remaining affine geometry obligation is a pair-indexed C1 candidate producer
whose union covers the intended physical region and whose local COV theorem
is hereditary under measurable restriction.

Focused root replay passed on 2026-09-24.  Registration and aggregate replay
are tracked separately in the evidence record.
-/

namespace VPSP.N1AffinePairIndexedC1CoverAwareRepartition20260924

open Filter Set Topology MeasureTheory
open VPSP.P2NSRSCountableOwnershipCover
open VPSP.N1AffineCountableC1RefinementCoverObstruction20260924
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G1_2AffineJointCanonicalChildBridge20260924
open VPSP.G2_2AffineSheetSkeleton20260923

noncomputable section

/-- Natural-number presentation of a literal pair-indexed family. -/
def pairEncodedCandidate {X : Type*} (candidate : ℕ × ℕ → Set X)
    (n : ℕ) : Set X :=
  candidate (Nat.unpair n)

/-- The actual cell owned by pair `p`: points in its candidate which did not
occur in any earlier encoded candidate. -/
def pairOwnedC1Cell {X : Type*} (candidate : ℕ × ℕ → Set X)
    (p : ℕ × ℕ) : Set X :=
  disjointifyCover (pairEncodedCandidate candidate) (Nat.pair p.1 p.2)

/-- Reindexing a natural family by `Nat.unpair` and back by `Nat.pair` does
not change its union. -/
theorem iUnion_pair_reindex {X : Type*} (U : ℕ → Set X) :
    (⋃ p : ℕ × ℕ, U (Nat.pair p.1 p.2)) = ⋃ n, U n := by
  ext x
  constructor
  · intro hx
    rcases Set.mem_iUnion.mp hx with ⟨p, hp⟩
    exact Set.mem_iUnion.mpr ⟨Nat.pair p.1 p.2, hp⟩
  · intro hx
    rcases Set.mem_iUnion.mp hx with ⟨n, hn⟩
    refine Set.mem_iUnion.mpr ⟨Nat.unpair n, ?_⟩
    simpa only [Nat.pair_unpair] using hn

/-- The encoded candidate family has exactly the original pair-indexed
union. -/
theorem iUnion_pairEncodedCandidate {X : Type*}
    (candidate : ℕ × ℕ → Set X) :
    (⋃ n, pairEncodedCandidate candidate n) = ⋃ p, candidate p := by
  ext x
  constructor
  · intro hx
    rcases Set.mem_iUnion.mp hx with ⟨n, hn⟩
    exact Set.mem_iUnion.mpr ⟨Nat.unpair n, hn⟩
  · intro hx
    rcases Set.mem_iUnion.mp hx with ⟨p, hp⟩
    refine Set.mem_iUnion.mpr ⟨Nat.pair p.1 p.2, ?_⟩
    simpa only [pairEncodedCandidate, Nat.unpair_pair] using hp

theorem measurableSet_pairOwnedC1Cell
    {X : Type*} [MeasurableSpace X]
    (candidate : ℕ × ℕ → Set X)
    (hcandidate : ∀ p, MeasurableSet (candidate p)) (p : ℕ × ℕ) :
    MeasurableSet (pairOwnedC1Cell candidate p) := by
  exact measurableSet_disjointifyCover _
    (fun n => hcandidate (Nat.unpair n)) (Nat.pair p.1 p.2)

theorem pairOwnedC1Cell_subset_candidate
    {X : Type*} (candidate : ℕ × ℕ → Set X) (p : ℕ × ℕ) :
    pairOwnedC1Cell candidate p ⊆ candidate p := by
  intro x hx
  have hxCandidate : x ∈ pairEncodedCandidate candidate (Nat.pair p.1 p.2) := hx.1
  simpa only [pairEncodedCandidate, Nat.unpair_pair] using hxCandidate

theorem pairwiseDisjoint_pairOwnedC1Cell
    {X : Type*} (candidate : ℕ × ℕ → Set X) :
    Pairwise (Function.onFun Disjoint (pairOwnedC1Cell candidate)) := by
  intro p q hpq
  have hpair : Nat.pair p.1 p.2 ≠ Nat.pair q.1 q.2 := by
    intro h
    apply hpq
    have hu := congrArg Nat.unpair h
    simpa only [Nat.unpair_pair] using hu
  exact pairwiseDisjoint_disjointifyCover (pairEncodedCandidate candidate) hpair

/-- Least-index ownership preserves the exact union of a pair-indexed
candidate cover. -/
theorem iUnion_pairOwnedC1Cell
    {X : Type*} (candidate : ℕ × ℕ → Set X) :
    (⋃ p, pairOwnedC1Cell candidate p) = ⋃ p, candidate p := by
  calc
    (⋃ p, pairOwnedC1Cell candidate p) =
        ⋃ n, disjointifyCover (pairEncodedCandidate candidate) n := by
          simpa only [pairOwnedC1Cell] using
            iUnion_pair_reindex
              (fun n => disjointifyCover (pairEncodedCandidate candidate) n)
    _ = ⋃ n, pairEncodedCandidate candidate n :=
      iUnion_disjointifyCover_eq (pairEncodedCandidate candidate)
    _ = ⋃ p, candidate p := iUnion_pairEncodedCandidate candidate

/-- Under an exact candidate cover, every owned cell is a literal subset of
the target and can therefore be used as its term's assembly support. -/
theorem pairOwnedC1Cell_subset_target
    {X : Type*} (candidate : ℕ × ℕ → Set X) {target : Set X}
    (hcover : (⋃ p, candidate p) = target) (p : ℕ × ℕ) :
    pairOwnedC1Cell candidate p ⊆ target := by
  intro x hx
  rw [← hcover]
  exact Set.mem_iUnion.mpr
    ⟨p, pairOwnedC1Cell_subset_candidate candidate p hx⟩

/-- A cover-producing family of local C1 domains.  `LocalCOV p S` is the
exact termwise statement consumed downstream for pair `p` on physical set
`S`.  The restriction field makes explicit the property used after ownership
subtraction. -/
structure PairIndexedC1CandidateCover
    (X : Type*) [MeasurableSpace X]
    (target : Set X)
    (LocalCOV : (ℕ × ℕ) → Set X → Prop) where
  candidate : ℕ × ℕ → Set X
  candidate_measurable : ∀ p, MeasurableSet (candidate p)
  candidate_cover : (⋃ p, candidate p) = target
  candidate_localCOV : ∀ p, LocalCOV p (candidate p)
  localCOV_of_measurable_subset : ∀ p (S : Set X),
    MeasurableSet S → S ⊆ candidate p → LocalCOV p (candidate p) → LocalCOV p S

/-- Output of the cover-aware producer.  It packages the actual pair-indexed
cells together with the generic refinement certificate and the termwise local
COV payload on those identical cells. -/
structure PairIndexedC1OwnedCover
    (X : Type*) [MeasurableSpace X]
    (target : Set X)
    (LocalCOV : (ℕ × ℕ) → Set X → Prop) where
  candidate : ℕ × ℕ → Set X
  cell : ℕ × ℕ → Set X
  coverCertificate : CountableRefinedCellCoverCertificate candidate cell target
  cell_subset_target : ∀ p, cell p ⊆ target
  termwise_localCOV : ∀ p, LocalCOV p (cell p)

/-- Cover-aware pair-indexed producer.  This is the assembly step missing
from independent half-radius refinement: coverage is assumed only for the
overlapping C1 candidates and is then preserved exactly by ownership. -/
def PairIndexedC1CandidateCover.toOwnedCover
    {X : Type*} [MeasurableSpace X]
    {target : Set X} {LocalCOV : (ℕ × ℕ) → Set X → Prop}
    (C : PairIndexedC1CandidateCover X target LocalCOV) :
    PairIndexedC1OwnedCover X target LocalCOV where
  candidate := C.candidate
  cell := pairOwnedC1Cell C.candidate
  coverCertificate := {
    refined_measurable := measurableSet_pairOwnedC1Cell
      C.candidate C.candidate_measurable
    refined_pairwise_disjoint := pairwiseDisjoint_pairOwnedC1Cell C.candidate
    refined_subset_parent := pairOwnedC1Cell_subset_candidate C.candidate
    refined_cover := (iUnion_pairOwnedC1Cell C.candidate).trans C.candidate_cover }
  cell_subset_target := pairOwnedC1Cell_subset_target
    C.candidate C.candidate_cover
  termwise_localCOV := fun p =>
    C.localCOV_of_measurable_subset p (pairOwnedC1Cell C.candidate p)
      (measurableSet_pairOwnedC1Cell C.candidate C.candidate_measurable p)
      (pairOwnedC1Cell_subset_candidate C.candidate p)
      (C.candidate_localCOV p)

/-- The literal all-pair local-incidence premise required by the existing
selected-square/area-certificate producer when it is applied at the old
anchored centre of pair `p`.  The two indices are not collapsed: the centre
is the old anchored centre `p.1`, while the required canonical child is the
literal child `p.2`. -/
def HasLiteralAllPairCanonicalNeighbourhood
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) : Prop :=
  ∀ p : ℕ × ℕ,
    affineCanonicalChild hnonescape hne p.2 ∈
      nhdsWithin
        (A.allocation.anchored.center p.1 :
          VPSP.G2_2AffineSheetSkeleton20260923.Plane)
        affineSheetNSRSSkeleton.zeroFibre

/-- Two disjoint canonical children cannot both be relative neighbourhoods
of the same point of the zero fibre.  This is the first failing premise in a
literal attempt to run the existing arbitrary-index selected-square producer
at every pair while retaining the old anchored centre. -/
theorem not_hasLiteralAllPairCanonicalNeighbourhood
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) :
    ¬ HasLiteralAllPairCanonicalNeighbourhood A hnonescape hne := by
  intro hall
  let x : VPSP.G2_2AffineSheetSkeleton20260923.Plane :=
    A.allocation.anchored.center 0
  have hxzero : x ∈ affineSheetNSRSSkeleton.zeroFibre :=
    (A.allocation.anchored.center 0).property
  have hxchild : ∀ k : ℕ, x ∈ affineCanonicalChild hnonescape hne k := by
    intro k
    have hlocal := hall (0, k)
    exact mem_of_mem_nhdsWithin hxzero hlocal
  have hdisjoint : Disjoint
      (affineCanonicalChild hnonescape hne 0)
      (affineCanonicalChild hnonescape hne 1) :=
    pairwiseDisjoint_nearLevelCanonicalAllocatedStratumSlice
      affineSheetNSRSSkeleton affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne (by norm_num)
  exact Set.disjoint_left.mp hdisjoint (hxchild 0) (hxchild 1)

end
end VPSP.N1AffinePairIndexedC1CoverAwareRepartition20260924

#print axioms VPSP.N1AffinePairIndexedC1CoverAwareRepartition20260924.iUnion_pairOwnedC1Cell
#print axioms VPSP.N1AffinePairIndexedC1CoverAwareRepartition20260924.PairIndexedC1CandidateCover.toOwnedCover
#print axioms VPSP.N1AffinePairIndexedC1CoverAwareRepartition20260924.not_hasLiteralAllPairCanonicalNeighbourhood
