import Research.NoiseSelectedRectification.P2NSRSCanonicalSliceCharge
import Research.NoiseSelectedRectification.P2NSRSCountableOwnershipCover

/-!
# Finite rectangle refinement of allocated literal zero slices

This is slice-side bookkeeping only.  A finite Borel rectangle family can be
made disjoint on a finite union of already allocated literal zero slices, and
the intrinsic measure then splits exactly once over the resulting pieces.
It does not cover an ambient source head or compare ambient Gaussian mass to
the slice charge.
-/

namespace VPSP.P2NSRSFiniteAllocatedSliceRectangleRefinement

open MeasureTheory Set
open scoped BigOperators ENNReal
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSNearLevelFrozenGramInterface VPSP.P2NSRSCanonicalSliceCharge
open VPSP.P2NSRSCountableOwnershipCover

noncomputable section

/-- The part of a finite allocated literal zero-slice head assigned to one
rectangle, after the rectangles have been disjointified in their given order.
The charge remains a restriction of the one existing intrinsic measure. -/
def nearLevelAllocatedStratumHeadRectangleSlicePiece
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (head : Finset ℕ)
    (rectangle : ℕ → Set (NSRSAmbient d)) (n : ℕ) : Set (NSRSAmbient d) :=
  nearLevelCanonicalAllocatedStratumHead data hclean howner hnonescape hne head ∩
    disjointifyCover rectangle n

theorem measurableSet_nearLevelAllocatedStratumHeadRectangleSlicePiece
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (head : Finset ℕ)
    (rectangle : ℕ → Set (NSRSAmbient d))
    (hrectangle : ∀ n, MeasurableSet (rectangle n)) (n : ℕ) :
    MeasurableSet
      (nearLevelAllocatedStratumHeadRectangleSlicePiece
        data hclean howner hnonescape hne head rectangle n) := by
  exact (measurableSet_nearLevelCanonicalAllocatedStratumHead
    data hclean howner hnonescape hne head).inter
      (measurableSet_disjointifyCover rectangle hrectangle n)

theorem pairwiseDisjoint_nearLevelAllocatedStratumHeadRectangleSlicePiece
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (head : Finset ℕ)
    (rectangle : ℕ → Set (NSRSAmbient d)) :
    Pairwise (Function.onFun Disjoint
      (nearLevelAllocatedStratumHeadRectangleSlicePiece
        data hclean howner hnonescape hne head rectangle)) := by
  intro i j hij
  refine Set.disjoint_left.2 ?_
  intro z hzi hzj
  exact (pairwiseDisjoint_disjointifyCover rectangle hij).le_bot ⟨hzi.2, hzj.2⟩

theorem nearLevelAllocatedStratumHeadRectangleSlicePiece_subset_rectangle
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (head : Finset ℕ)
    (rectangle : ℕ → Set (NSRSAmbient d)) (n : ℕ) :
    nearLevelAllocatedStratumHeadRectangleSlicePiece
      data hclean howner hnonescape hne head rectangle n ⊆ rectangle n := by
  intro z hz
  exact hz.2.1

/-- Under a supplied finite cover of the finite allocated slice head, the
rectangle pieces are measurable, pairwise disjoint, finite in support, and
reassemble that slice head exactly.  This makes a finite local charge split
available without assigning any charge to off-fibre ambient points. -/
theorem finite_allocatedStratumHead_refines_to_disjoint_borel_rectangleSlices
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (head : Finset ℕ)
    (rectangle : ℕ → Set (NSRSAmbient d)) (N : ℕ)
    (hrectangle : ∀ n, MeasurableSet (rectangle n))
    (hfinite : ∀ n, N ≤ n → rectangle n = ∅)
    (hcover : nearLevelCanonicalAllocatedStratumHead data hclean howner hnonescape hne head ⊆
      ⋃ n, rectangle n) :
    (∀ n, MeasurableSet (nearLevelAllocatedStratumHeadRectangleSlicePiece
      data hclean howner hnonescape hne head rectangle n)) ∧
    Pairwise (Function.onFun Disjoint (nearLevelAllocatedStratumHeadRectangleSlicePiece
      data hclean howner hnonescape hne head rectangle)) ∧
    (∀ n, nearLevelAllocatedStratumHeadRectangleSlicePiece
      data hclean howner hnonescape hne head rectangle n ⊆ rectangle n) ∧
    (∀ n, N ≤ n → nearLevelAllocatedStratumHeadRectangleSlicePiece
      data hclean howner hnonescape hne head rectangle n = ∅) ∧
    nearLevelCanonicalAllocatedStratumHead data hclean howner hnonescape hne head =
      ⋃ n ∈ (Finset.range N : Set ℕ),
        nearLevelAllocatedStratumHeadRectangleSlicePiece
          data hclean howner hnonescape hne head rectangle n := by
  refine ⟨fun n => measurableSet_nearLevelAllocatedStratumHeadRectangleSlicePiece
    data hclean howner hnonescape hne head rectangle hrectangle n,
    pairwiseDisjoint_nearLevelAllocatedStratumHeadRectangleSlicePiece
      data hclean howner hnonescape hne head rectangle,
    fun n => nearLevelAllocatedStratumHeadRectangleSlicePiece_subset_rectangle
      data hclean howner hnonescape hne head rectangle n, ?_, ?_⟩
  · intro n hn
    apply Set.eq_empty_iff_forall_notMem.2
    intro z hz
    have hrect : z ∈ rectangle n :=
      nearLevelAllocatedStratumHeadRectangleSlicePiece_subset_rectangle
        data hclean howner hnonescape hne head rectangle n hz
    rw [hfinite n hn] at hrect
    exact hrect
  · apply Set.Subset.antisymm
    · intro z hz
      have hzcover : z ∈ ⋃ n, rectangle n := hcover hz
      rw [← iUnion_disjointifyCover_eq rectangle] at hzcover
      rcases Set.mem_iUnion.1 hzcover with ⟨n, hn⟩
      have hnlt : n < N := by
        by_contra hnot
        have hNn : N ≤ n := Nat.le_of_not_gt hnot
        have hrect : z ∈ rectangle n := hn.1
        rw [hfinite n hNn] at hrect
        exact hrect
      refine Set.mem_iUnion.2 ⟨n, Set.mem_iUnion.2 ⟨Finset.mem_range.mpr hnlt, ?_⟩⟩
      exact ⟨hz, hn⟩
    · intro z hz
      rcases Set.mem_iUnion.1 hz with ⟨n, hn⟩
      rcases Set.mem_iUnion.1 hn with ⟨_, hn⟩
      exact hn.1

/-- The preceding finite refinement splits the actual intrinsic measure of a
covered allocated slice head into one charge per disjoint rectangle piece.
This is an equality of slice measures only; no ambient measure comparison is
present in its hypotheses or conclusion. -/
theorem intrinsicMeasure_allocatedStratumHead_eq_sum_rectangleSlicePiece
    {d m : ℕ} {ι : Type*} [Countable ι]
    (q : ℕ) (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (stratumDim : ι → ℕ) (head : Finset ℕ)
    (rectangle : ℕ → Set (NSRSAmbient d)) (N : ℕ)
    (hrectangle : ∀ n, MeasurableSet (rectangle n))
    (hfinite : ∀ n, N ≤ n → rectangle n = ∅)
    (hcover : nearLevelCanonicalAllocatedStratumHead data hclean howner hnonescape hne head ⊆
      ⋃ n, rectangle n) :
    intrinsicMeasure q data hclean stratumDim
      (nearLevelCanonicalAllocatedStratumHead data hclean howner hnonescape hne head) =
      ∑ n ∈ Finset.range N, intrinsicMeasure q data hclean stratumDim
        (nearLevelAllocatedStratumHeadRectangleSlicePiece
          data hclean howner hnonescape hne head rectangle n) := by
  rw [finite_allocatedStratumHead_refines_to_disjoint_borel_rectangleSlices
    data hclean howner hnonescape hne head rectangle N hrectangle hfinite hcover |>.2.2.2.2]
  apply measure_biUnion_finset
  · intro i hi j hj hij
    exact pairwiseDisjoint_nearLevelAllocatedStratumHeadRectangleSlicePiece
      data hclean howner hnonescape hne head rectangle hij
  · intro n hn
    exact measurableSet_nearLevelAllocatedStratumHeadRectangleSlicePiece
      data hclean howner hnonescape hne head rectangle hrectangle n

end
end VPSP.P2NSRSFiniteAllocatedSliceRectangleRefinement

#print axioms VPSP.P2NSRSFiniteAllocatedSliceRectangleRefinement.finite_allocatedStratumHead_refines_to_disjoint_borel_rectangleSlices
#print axioms VPSP.P2NSRSFiniteAllocatedSliceRectangleRefinement.intrinsicMeasure_allocatedStratumHead_eq_sum_rectangleSlicePiece
