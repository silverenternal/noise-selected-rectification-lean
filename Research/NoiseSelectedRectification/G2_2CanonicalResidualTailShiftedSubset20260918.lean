import Research.NoiseSelectedRectification.P2NSRSNearLevelPhysicalAllocation

/-!
# Canonical residual tails are contained in shifted allocated-cell unions

The near-level allocation is a countable disjoint cover of the whole residual
near-level set.  Removing the first `N` allocated cells therefore leaves only
indices `n + N`; this file records that elementary but necessary set-theoretic
bridge.  It does not identify an arbitrary physical tail with this residual
tail, nor does it provide the missing local posterior envelope.
-/

namespace VPSP.G2_2CanonicalResidualTailShiftedSubset

open Set
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSCanonicalPhysicalRegion

noncomputable section

/-- The finite initial segment of the canonical allocated-cell cover. -/
def canonicalAllocatedFiniteHead
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (N : ℕ) : Set (NSRSAmbient d) :=
  ⋃ n ∈ Finset.range N,
    nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n

/-- The residual tail after removing the first `N` canonical allocated cells. -/
def canonicalAllocatedResidualTail
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (N : ℕ) : Set (NSRSAmbient d) :=
  nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne \
    canonicalAllocatedFiniteHead data hclean howner hnonescape hne N

/-- Every point of the canonical residual tail lies in a shifted allocated
cell.  The proof uses only the exact allocation-region definition and natural
number decomposition; no image-realization or posterior estimate is used. -/
theorem canonicalAllocatedResidualTail_subset_shiftedAllocatedUnion
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (N : ℕ) :
    canonicalAllocatedResidualTail data hclean howner hnonescape hne N ⊆
      ⋃ i : ℕ, nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne (i + N) := by
  intro x hx
  have hxRegion : x ∈ nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne := hx.1
  rcases Set.mem_iUnion.1 hxRegion with ⟨n, hxn⟩
  have hnNotHead : n ∉ Finset.range N := by
    intro hn
    apply hx.2
    exact Set.mem_iUnion.2 ⟨n, Set.mem_iUnion.2 ⟨hn, hxn⟩⟩
  have hNle : N ≤ n := by
    exact Nat.le_of_not_gt (by simpa [Finset.mem_range] using hnNotHead)
  obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le hNle
  have hin : n = i + N := by
    calc
      n = N + i := hi
      _ = i + N := Nat.add_comm _ _
  rw [hin] at hxn
  exact Set.mem_iUnion.2 ⟨i, hxn⟩

/-- The canonical residual tail is, in fact, exactly the shifted union.  This
stronger equality is useful when the physical tail is defined by this finite
cell truncation; arbitrary physical tails still require a separate inclusion
hypothesis. -/
theorem canonicalAllocatedResidualTail_eq_shiftedAllocatedUnion
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (N : ℕ) :
    canonicalAllocatedResidualTail data hclean howner hnonescape hne N =
      ⋃ i : ℕ, nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne (i + N) := by
  apply Set.Subset.antisymm
  · exact canonicalAllocatedResidualTail_subset_shiftedAllocatedUnion
      data hclean howner hnonescape hne N
  · intro x hx
    rcases Set.mem_iUnion.1 hx with ⟨i, hxi⟩
    refine ⟨?_, ?_⟩
    · exact Set.mem_iUnion.2 ⟨i + N, hxi⟩
    · intro hhead
      rcases Set.mem_iUnion.1 hhead with ⟨n, hhead⟩
      rcases Set.mem_iUnion.1 hhead with ⟨hn, hxn⟩
      have heq : n = i + N := by
        by_contra hneq
        have hdisj := pairwiseDisjoint_nearLevelCanonicalAllocatedCell
          data hclean howner hnonescape hne hneq
        exact (Set.disjoint_left.1 hdisj hxn hxi)
      have hlt : n < N := Finset.mem_range.1 hn
      omega

end
end VPSP.G2_2CanonicalResidualTailShiftedSubset

#print axioms VPSP.G2_2CanonicalResidualTailShiftedSubset.canonicalAllocatedResidualTail_subset_shiftedAllocatedUnion
#print axioms VPSP.G2_2CanonicalResidualTailShiftedSubset.canonicalAllocatedResidualTail_eq_shiftedAllocatedUnion
