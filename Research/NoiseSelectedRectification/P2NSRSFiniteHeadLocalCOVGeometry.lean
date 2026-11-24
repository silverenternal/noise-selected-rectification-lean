import Research.NoiseSelectedRectification.P2NSRSFiniteSourceHeadRefinement

/-!
# Derived finite COV geometry on compact zero-fibre heads

A compact literal zero-fibre core has a finite cover by the already-derived
canonical physical sources.  Since every such source has a reciprocal-grid
local COV certificate, finiteness yields one physical radius and Jacobian
lower bound valid at every selected source centre.  This is a finite-cover
and local-geometry theorem; it does not claim that the finite open cover is
disjoint or replaces the promoted near-level allocation.
-/

namespace VPSP.P2NSRSFiniteHeadLocalCOVGeometry

open Set Topology
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSCanonicalCellCover
open VPSP.P2NSRSCanonicalGridCOV
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSFiniteSourceHeadRefinement
open VPSP.P2NSRSCanonicalPhysicalRegion

noncomputable section

/-- A compact zero-fibre set has a finite canonical-source cover whose
selected source centres share one positive physical COV radius and one
positive determinant lower bound.  Both constants are obtained by the
finite infimum of the existing reciprocal-grid certificates. -/
theorem exists_finset_canonicalSource_cover_compact_zeroFibre_with_common_COV
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (K : Set (NSRSAmbient d)) (hcompact : IsCompact K)
    (hK : K ⊆ data.zeroFibre) :
    ∃ (head : Finset (CanonicalSourceIndex data)) (r c : ℝ),
      0 < r ∧ 0 < c ∧
      K ⊆ canonicalSourceHeadRegion data hclean howner head ∧
      ∀ i ∈ head, IsCanonicalOwnedCOVCell data hclean i.1 i.2 r c := by
  obtain ⟨head, hcover⟩ :=
    exists_finset_canonicalSourceOfIndex_cover_compact_zeroFibre
      data hclean howner K hcompact hK
  by_cases hhead : head.Nonempty
  · let radius : CanonicalSourceIndex data → ℝ := fun i =>
      1 / ((reciprocalGridCanonicalOwnedCOVCellIndex data hclean howner i.1 i.2 : ℝ) + 1)
    let r := head.inf' hhead radius
    have hr : 0 < r := by
      exact (Finset.lt_inf'_iff _).mpr fun i _hi =>
        reciprocalGridCanonicalOwnedCOVCellRadius_pos data hclean howner i.1 i.2
    refine ⟨head, r, r, hr, hr, hcover, ?_⟩
    intro i hi
    have hle : r ≤ radius i := Finset.inf'_le _ hi
    exact isCanonicalOwnedCOVCell_mono data hclean i.1 i.2
      (reciprocalGridCanonicalOwnedCOVCell_spec data hclean howner i.1 i.2)
      hr hle hr hle
  · refine ⟨head, 1, 1, by norm_num, by norm_num, hcover, ?_⟩
    intro i hi
    exact False.elim (hhead ⟨i, hi⟩)

/-- The finite compact-core cover can be cut from the one promoted near-level
allocation and reassembled with its literal remainder.  The finite cover and
the shared COV constants are derived above; the final two conclusions are the
exact set reassembly of that same allocation. -/
theorem exists_compact_zeroFibre_head_with_common_COV_and_reassembly
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (K : Set (NSRSAmbient d)) (hcompact : IsCompact K)
    (hK : K ⊆ data.zeroFibre) :
    ∃ (head : Finset (CanonicalSourceIndex data)) (r c : ℝ),
      0 < r ∧ 0 < c ∧
      K ⊆ nearLevelAllocatedSourceHead data hclean howner hnonescape hne head ∧
      (∀ i ∈ head, IsCanonicalOwnedCOVCell data hclean i.1 i.2 r c) ∧
      Disjoint
        (nearLevelAllocatedSourceHead data hclean howner hnonescape hne head)
        (nearLevelAllocatedSourceTail data hclean howner hnonescape hne head) ∧
      nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne =
        nearLevelAllocatedSourceHead data hclean howner hnonescape hne head ∪
          nearLevelAllocatedSourceTail data hclean howner hnonescape hne head := by
  obtain ⟨head, r, c, hr, hc, hcover, hcov⟩ :=
    exists_finset_canonicalSource_cover_compact_zeroFibre_with_common_COV
      data hclean howner K hcompact hK
  refine ⟨head, r, c, hr, hc, ?_, hcov,
    disjoint_nearLevelAllocatedSourceHead_tail data hclean howner hnonescape hne head,
    nearLevelCanonicalAllocatedRegion_eq_sourceHead_union_sourceTail
      data hclean howner hnonescape hne head⟩
  intro z hz
  exact ⟨zeroFibre_subset_nearLevelCanonicalAllocatedRegion
    data hclean howner hnonescape hne (hK hz), hcover hz⟩

end

end VPSP.P2NSRSFiniteHeadLocalCOVGeometry

#print axioms VPSP.P2NSRSFiniteHeadLocalCOVGeometry.exists_finset_canonicalSource_cover_compact_zeroFibre_with_common_COV
#print axioms VPSP.P2NSRSFiniteHeadLocalCOVGeometry.exists_compact_zeroFibre_head_with_common_COV_and_reassembly
