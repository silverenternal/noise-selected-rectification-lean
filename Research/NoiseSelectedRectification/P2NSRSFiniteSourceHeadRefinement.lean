import Research.NoiseSelectedRectification.P2NSRSNearLevelPhysicalAllocation

/-!
# Finite-source-head refinement of the one NSR-S physical allocation

The intrinsic `G_q` budget chooses compact stratum cores and a finite union of
already-derived canonical sources.  This file records the only permissible
way to use that finite head: intersect it with the existing near-level Borel
allocation and leave the literal remainder as its complement *inside the
same allocation*.  It introduces no replacement atlas or second tail.
-/

namespace VPSP.P2NSRSFiniteSourceHeadRefinement

open Filter Topology MeasureTheory Set
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSCanonicalPhysicalRegion

noncomputable section

/-- The finite physical source head, cut from the already-promoted near-level
allocation. -/
def nearLevelAllocatedSourceHead
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (head : Finset (CanonicalSourceIndex data)) : Set (NSRSAmbient d) :=
  nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne ∩
    canonicalSourceHeadRegion data hclean howner head

/-- The residual physical region after the finite source head is removed.
Its definition is relative to the original promoted allocation, so it cannot
silently become a second complement/tail object. -/
def nearLevelAllocatedSourceTail
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (head : Finset (CanonicalSourceIndex data)) : Set (NSRSAmbient d) :=
  nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne \
    nearLevelAllocatedSourceHead data hclean howner hnonescape hne head

theorem measurableSet_nearLevelAllocatedSourceHead
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (head : Finset (CanonicalSourceIndex data)) :
    MeasurableSet (nearLevelAllocatedSourceHead data hclean howner hnonescape hne head) := by
  exact (measurableSet_nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne).inter
    (isOpen_canonicalSourceHeadRegion data hclean howner head).measurableSet

theorem measurableSet_nearLevelAllocatedSourceTail
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (head : Finset (CanonicalSourceIndex data)) :
    MeasurableSet (nearLevelAllocatedSourceTail data hclean howner hnonescape hne head) := by
  unfold nearLevelAllocatedSourceTail
  exact (measurableSet_nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne).diff
    (measurableSet_nearLevelAllocatedSourceHead data hclean howner hnonescape hne head)

theorem disjoint_nearLevelAllocatedSourceHead_tail
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (head : Finset (CanonicalSourceIndex data)) :
    Disjoint (nearLevelAllocatedSourceHead data hclean howner hnonescape hne head)
      (nearLevelAllocatedSourceTail data hclean howner hnonescape hne head) := by
  refine Set.disjoint_left.2 ?_
  intro x hxHead hxTail
  exact hxTail.2 hxHead

theorem nearLevelCanonicalAllocatedRegion_eq_sourceHead_union_sourceTail
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (head : Finset (CanonicalSourceIndex data)) :
    nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne =
      nearLevelAllocatedSourceHead data hclean howner hnonescape hne head ∪
        nearLevelAllocatedSourceTail data hclean howner hnonescape hne head := by
  ext x
  constructor
  · intro hx
    by_cases hxHead : x ∈ nearLevelAllocatedSourceHead data hclean howner hnonescape hne head
    · exact Or.inl hxHead
    · exact Or.inr ⟨hx, hxHead⟩
  · intro hx
    rcases hx with hx | hx
    · exact hx.1
    · exact hx.1

/-- Exact integrable reassembly over the finite head and its residual inside
the original near-level allocation.  Later N1/N2 estimates may bound the tail,
but may not replace this identity by an unrelated chart series. -/
theorem integralOn_nearLevelCanonicalAllocatedRegion_eq_sourceHead_add_sourceTail
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (head : Finset (CanonicalSourceIndex data))
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (mu : Measure (NSRSAmbient d)) (f : NSRSAmbient d → X) (hf : Integrable f mu) :
    (∫ x in nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne, f x ∂mu) =
      (∫ x in nearLevelAllocatedSourceHead data hclean howner hnonescape hne head, f x ∂mu) +
        ∫ x in nearLevelAllocatedSourceTail data hclean howner hnonescape hne head, f x ∂mu := by
  rw [nearLevelCanonicalAllocatedRegion_eq_sourceHead_union_sourceTail
    data hclean howner hnonescape hne head]
  exact MeasureTheory.setIntegral_union
    (disjoint_nearLevelAllocatedSourceHead_tail data hclean howner hnonescape hne head)
    (measurableSet_nearLevelAllocatedSourceTail data hclean howner hnonescape hne head)
    hf.integrableOn hf.integrableOn

end

end VPSP.P2NSRSFiniteSourceHeadRefinement

#print axioms VPSP.P2NSRSFiniteSourceHeadRefinement.integralOn_nearLevelCanonicalAllocatedRegion_eq_sourceHead_add_sourceTail
