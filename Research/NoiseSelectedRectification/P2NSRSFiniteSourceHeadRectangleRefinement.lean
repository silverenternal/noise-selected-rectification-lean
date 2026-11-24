import Research.NoiseSelectedRectification.P2NSRSFiniteSourceHeadRefinement

/-!
# Finite local-rectangle refinement of a canonical source head

A finite local-rectangle cover is only useful for the promoted allocation if
it is made disjoint *inside that allocation*.  This module performs that
bookkeeping operation.  The rectangle cover is an explicit premise: the
available local rectangle API is pointwise existential and does not yet
derive a finite cover of an ambient source head.

There is deliberately no charge, coarea, or small-noise conclusion here.
-/

namespace VPSP.P2NSRSFiniteSourceHeadRectangleRefinement

open Filter Topology MeasureTheory Set
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSFiniteSourceHeadRefinement
open VPSP.P2NSRSCountableOwnershipCover
open VPSP.P2NSRSCanonicalPhysicalRegion

noncomputable section

/-- The `n`th local-rectangle piece of a finite source head.  The ambient
rectangle family is disjointified first, then restricted to the already
promoted head; this preserves both the allocation and the rectangle owner. -/
def nearLevelAllocatedSourceHeadRectanglePiece
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (head : Finset (CanonicalSourceIndex data))
    (rectangle : ℕ → Set (NSRSAmbient d)) (n : ℕ) : Set (NSRSAmbient d) :=
  nearLevelAllocatedSourceHead data hclean howner hnonescape hne head ∩
    disjointifyCover rectangle n

theorem measurableSet_nearLevelAllocatedSourceHeadRectanglePiece
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (head : Finset (CanonicalSourceIndex data))
    (rectangle : ℕ → Set (NSRSAmbient d))
    (hrectangle : ∀ n, MeasurableSet (rectangle n)) (n : ℕ) :
    MeasurableSet
      (nearLevelAllocatedSourceHeadRectanglePiece data hclean howner hnonescape hne head rectangle n) := by
  exact (measurableSet_nearLevelAllocatedSourceHead data hclean howner hnonescape hne head).inter
    (measurableSet_disjointifyCover rectangle hrectangle n)

theorem pairwiseDisjoint_nearLevelAllocatedSourceHeadRectanglePiece
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (head : Finset (CanonicalSourceIndex data))
    (rectangle : ℕ → Set (NSRSAmbient d)) :
    Pairwise (Function.onFun Disjoint
      (nearLevelAllocatedSourceHeadRectanglePiece data hclean howner hnonescape hne head rectangle)) := by
  intro i j hij
  refine Set.disjoint_left.2 ?_
  intro z hzi hzj
  exact (pairwiseDisjoint_disjointifyCover rectangle hij).le_bot ⟨hzi.2, hzj.2⟩

theorem nearLevelAllocatedSourceHeadRectanglePiece_subset_rectangle
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (head : Finset (CanonicalSourceIndex data))
    (rectangle : ℕ → Set (NSRSAmbient d)) (n : ℕ) :
    nearLevelAllocatedSourceHeadRectanglePiece data hclean howner hnonescape hne head rectangle n ⊆
      rectangle n := by
  intro z hz
  exact hz.2.1

/-- A finite Borel rectangle family always disjointifies the part of the
source head which it actually covers.  Unlike the next theorem, this has no
premise asserting that the rectangles cover the whole ambient source head.
The reassembled set is deliberately the restricted region
`H ∩ ⋃ n, rectangle n`. -/
theorem finite_restricted_sourceHead_refines_to_disjoint_borel_rectangles
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (head : Finset (CanonicalSourceIndex data))
    (rectangle : ℕ → Set (NSRSAmbient d)) (N : ℕ)
    (hrectangle : ∀ n, MeasurableSet (rectangle n))
    (hfinite : ∀ n, N ≤ n → rectangle n = ∅) :
    (∀ n, MeasurableSet
      (nearLevelAllocatedSourceHeadRectanglePiece data hclean howner hnonescape hne head rectangle n)) ∧
    Pairwise (Function.onFun Disjoint
      (nearLevelAllocatedSourceHeadRectanglePiece data hclean howner hnonescape hne head rectangle)) ∧
    (∀ n, nearLevelAllocatedSourceHeadRectanglePiece
      data hclean howner hnonescape hne head rectangle n ⊆ rectangle n) ∧
    (∀ n, N ≤ n → nearLevelAllocatedSourceHeadRectanglePiece
      data hclean howner hnonescape hne head rectangle n = ∅) ∧
    (nearLevelAllocatedSourceHead data hclean howner hnonescape hne head ∩ ⋃ n, rectangle n) =
      ⋃ n ∈ (Finset.range N : Set ℕ),
        nearLevelAllocatedSourceHeadRectanglePiece data hclean howner hnonescape hne head rectangle n := by
  refine ⟨fun n => measurableSet_nearLevelAllocatedSourceHeadRectanglePiece
    data hclean howner hnonescape hne head rectangle hrectangle n,
    pairwiseDisjoint_nearLevelAllocatedSourceHeadRectanglePiece
      data hclean howner hnonescape hne head rectangle,
    fun n => nearLevelAllocatedSourceHeadRectanglePiece_subset_rectangle
      data hclean howner hnonescape hne head rectangle n, ?_, ?_⟩
  · intro n hn
    apply Set.eq_empty_iff_forall_notMem.2
    intro z hz
    have hrect : z ∈ rectangle n := nearLevelAllocatedSourceHeadRectanglePiece_subset_rectangle
      data hclean howner hnonescape hne head rectangle n hz
    rw [hfinite n hn] at hrect
    exact hrect
  · apply Set.Subset.antisymm
    · intro z hz
      have hzcover : z ∈ ⋃ n, disjointifyCover rectangle n := by
        rw [iUnion_disjointifyCover_eq]
        exact hz.2
      rcases Set.mem_iUnion.1 hzcover with ⟨n, hn⟩
      have hnlt : n < N := by
        by_contra hnot
        have hNn : N ≤ n := Nat.le_of_not_gt hnot
        have hrect : z ∈ rectangle n := hn.1
        rw [hfinite n hNn] at hrect
        exact hrect
      refine Set.mem_iUnion.2 ⟨n, Set.mem_iUnion.2 ⟨Finset.mem_range.mpr hnlt, ?_⟩⟩
      exact ⟨hz.1, hn⟩
    · intro z hz
      rcases Set.mem_iUnion.1 hz with ⟨n, hn⟩
      rcases Set.mem_iUnion.1 hn with ⟨_, hn⟩
      exact ⟨hn.1, Set.mem_iUnion.2 ⟨n, hn.2.1⟩⟩

/-- A finite Borel local-rectangle cover of the existing source head has a
finite, pairwise-disjoint Borel refinement.  The equality is literal, not
only almost everywhere; later analytic work may freely weaken it to an a.e.
reassembly if its measure requires that form. -/
theorem finite_sourceHead_refines_to_disjoint_borel_rectangles
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (head : Finset (CanonicalSourceIndex data))
    (rectangle : ℕ → Set (NSRSAmbient d)) (N : ℕ)
    (hrectangle : ∀ n, MeasurableSet (rectangle n))
    (hfinite : ∀ n, N ≤ n → rectangle n = ∅)
    (hcover : nearLevelAllocatedSourceHead data hclean howner hnonescape hne head ⊆
      ⋃ n, rectangle n) :
    (∀ n, MeasurableSet
      (nearLevelAllocatedSourceHeadRectanglePiece data hclean howner hnonescape hne head rectangle n)) ∧
    Pairwise (Function.onFun Disjoint
      (nearLevelAllocatedSourceHeadRectanglePiece data hclean howner hnonescape hne head rectangle)) ∧
    (∀ n, nearLevelAllocatedSourceHeadRectanglePiece
      data hclean howner hnonescape hne head rectangle n ⊆ rectangle n) ∧
    (∀ n, N ≤ n → nearLevelAllocatedSourceHeadRectanglePiece
      data hclean howner hnonescape hne head rectangle n = ∅) ∧
    nearLevelAllocatedSourceHead data hclean howner hnonescape hne head =
      ⋃ n ∈ (Finset.range N : Set ℕ),
        nearLevelAllocatedSourceHeadRectanglePiece data hclean howner hnonescape hne head rectangle n := by
  refine ⟨fun n => measurableSet_nearLevelAllocatedSourceHeadRectanglePiece
    data hclean howner hnonescape hne head rectangle hrectangle n,
    pairwiseDisjoint_nearLevelAllocatedSourceHeadRectanglePiece
      data hclean howner hnonescape hne head rectangle,
    fun n => nearLevelAllocatedSourceHeadRectanglePiece_subset_rectangle
      data hclean howner hnonescape hne head rectangle n, ?_, ?_⟩
  · intro n hn
    apply Set.eq_empty_iff_forall_notMem.2
    intro z hz
    have : z ∈ rectangle n := nearLevelAllocatedSourceHeadRectanglePiece_subset_rectangle
      data hclean howner hnonescape hne head rectangle n hz
    rw [hfinite n hn] at this
    exact this
  · apply Set.Subset.antisymm
    · intro z hz
      have hzcover : z ∈ ⋃ n, rectangle n := hcover hz
      rw [← iUnion_disjointifyCover_eq rectangle] at hzcover
      rcases Set.mem_iUnion.1 hzcover with ⟨n, hn⟩
      have hnlt : n < N := by
        by_contra hnot
        have hNn : N ≤ n := Nat.le_of_not_gt hnot
        have hempty : rectangle n = ∅ := hfinite n hNn
        have hrect : z ∈ rectangle n := hn.1
        rw [hempty] at hrect
        exact hrect
      refine Set.mem_iUnion.2 ⟨n, Set.mem_iUnion.2 ⟨Finset.mem_range.mpr hnlt, ?_⟩⟩
      exact ⟨hz, hn⟩
    · intro z hz
      rcases Set.mem_iUnion.1 hz with ⟨n, hn⟩
      rcases Set.mem_iUnion.1 hn with ⟨_, hn⟩
      exact hn.1

end
end VPSP.P2NSRSFiniteSourceHeadRectangleRefinement

#print axioms VPSP.P2NSRSFiniteSourceHeadRectangleRefinement.finite_sourceHead_refines_to_disjoint_borel_rectangles
#print axioms VPSP.P2NSRSFiniteSourceHeadRectangleRefinement.finite_restricted_sourceHead_refines_to_disjoint_borel_rectangles
