import Research.NoiseSelectedRectification.N1CertifiedRadiusAnchoredAllocation20260925

/-!
# Finite-head compactness middleware for the second-stage allocation

The pure-dimensional head theorem selects a finite set of *indices*.  The
allocation API only gives measurable ambient cells, so it does not by itself
make their finite union compact.  This file exposes the exact additional
hypothesis needed by a later physical-head argument and proves the finite
union/remainder bookkeeping under that hypothesis.
-/
namespace VPSP.N2CompactAllocationHeadMiddleware20260925

open Set MeasureTheory
open scoped BigOperators
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.N1CertifiedRadiusAnchoredAllocation20260925

noncomputable section

/-- The exact zero fibre is closed under the existing clean regularity input. -/
theorem isClosed_zeroFibre_of_clean
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) :
    IsClosed data.zeroFibre := by
  change IsClosed (data.residual ⁻¹' ({0} : Set (NSRSAmbient m)))
  exact IsClosed.preimage (hclean.1.continuous.sub continuous_const) isClosed_singleton

/-- A finite collection of compact allocated ambient cells has compact union.
This is deliberately conditional: `CertifiedRadiusAnchoredSliceAllocation`
currently certifies measurability and disjointness, but not closedness of a
cell. -/
theorem isCompact_certifiedAmbientHead_of_compactCells
    {d m : ℕ} {ι : Type*} [Countable ι]
    {data : NSRSFibreSkeleton d m ι}
    {hclean : HasCleanStratumCompatibility data}
    (A : CertifiedRadiusAnchoredSliceAllocation data hclean)
    (head : Finset ℕ)
    (hcompact : ∀ i ∈ head, IsCompact (A.anchored.ambientCell i)) :
    IsCompact (⋃ i ∈ head, A.anchored.ambientCell i) := by
  exact head.isCompact_biUnion hcompact

/-- The zero-fibre part of a compact allocated head is compact whenever the
zero fibre is closed.  The latter is kept explicit because the allocation
interface currently records only a measurable zero fibre. -/
theorem isCompact_certifiedZeroFibreHead_of_compactCells_of_isClosed
    {d m : ℕ} {ι : Type*} [Countable ι]
    {data : NSRSFibreSkeleton d m ι}
    {hclean : HasCleanStratumCompatibility data}
    (A : CertifiedRadiusAnchoredSliceAllocation data hclean)
    (head : Finset ℕ)
    (hcompact : ∀ i ∈ head, IsCompact (A.anchored.ambientCell i)) :
    IsCompact (⋃ i ∈ head, A.anchored.ambientCell i ∩ data.zeroFibre) := by
  apply head.isCompact_biUnion
  intro i hi
  exact (hcompact i hi).inter_right (isClosed_zeroFibre_of_clean data hclean)

/-- The same compact zero-fibre conclusion with closedness discharged from
the live clean-stratum hypothesis. -/
theorem isCompact_certifiedZeroFibreHead_of_compactCells
    {d m : ℕ} {ι : Type*} [Countable ι]
    {data : NSRSFibreSkeleton d m ι}
    {hclean : HasCleanStratumCompatibility data}
    (A : CertifiedRadiusAnchoredSliceAllocation data hclean)
    (head : Finset ℕ)
    (hcompact : ∀ i ∈ head, IsCompact (A.anchored.ambientCell i)) :
    IsCompact (⋃ i ∈ head, A.anchored.ambientCell i ∩ data.zeroFibre) :=
  isCompact_certifiedZeroFibreHead_of_compactCells_of_isClosed A head hcompact

/-- Literal finite-head/tail decomposition for the same anchored allocation.
No compactness or limit claim is hidden in this identity. -/
theorem certifiedAmbientAllocation_eq_head_union_tail
    {d m : ℕ} {ι : Type*} [Countable ι]
    {data : NSRSFibreSkeleton d m ι}
    {hclean : HasCleanStratumCompatibility data}
    (A : CertifiedRadiusAnchoredSliceAllocation data hclean)
    (head : Finset ℕ) :
    (⋃ i, A.anchored.ambientCell i) =
      (⋃ i ∈ head, A.anchored.ambientCell i) ∪
        ((⋃ i, A.anchored.ambientCell i) \
          (⋃ i ∈ head, A.anchored.ambientCell i)) := by
  ext x
  constructor
  · intro hx
    by_cases hh : x ∈ ⋃ i ∈ head, A.anchored.ambientCell i
    · exact Or.inl hh
    · exact Or.inr ⟨hx, hh⟩
  · intro hx
    rcases hx with hx | hx
    · rcases Set.mem_iUnion.1 hx with ⟨i, hxi⟩
      rcases Set.mem_iUnion.1 hxi with ⟨hi, hxi⟩
      exact Set.mem_iUnion.2 ⟨i, hxi⟩
    · exact hx.1

end
end VPSP.N2CompactAllocationHeadMiddleware20260925

 #print axioms VPSP.N2CompactAllocationHeadMiddleware20260925.isClosed_zeroFibre_of_clean
#print axioms VPSP.N2CompactAllocationHeadMiddleware20260925.isCompact_certifiedAmbientHead_of_compactCells
#print axioms VPSP.N2CompactAllocationHeadMiddleware20260925.isCompact_certifiedZeroFibreHead_of_compactCells_of_isClosed
#print axioms VPSP.N2CompactAllocationHeadMiddleware20260925.certifiedAmbientAllocation_eq_head_union_tail
