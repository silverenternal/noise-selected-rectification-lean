import Research.NoiseSelectedRectification.G1_2AnchoredCanonicalJointRefinementAlgebra20260924

/-!
# Exact image algebra for anchored/canonical joint refinement

The generic joint cells are formed in an anchored tangent domain by
intersecting with the preimage of a canonical physical piece.  This file
records the complementary image-side identities: taking the actual-slice
image commutes exactly with that refinement.  It is purely set-theoretic; it
constructs no canonical family, allocation, charge, or nonescape datum.
-/

namespace VPSP.G1_2ActualSliceJointRefinementImage20260924

open Set
open VPSP.G1_2AnchoredCanonicalJointRefinementAlgebra20260924

noncomputable section

/-- The image of one anchored/canonical cross-cell is exactly the old slice
image intersected with that canonical piece. -/
theorem image_jointCell_eq
    {α β ι κ : Type*} (anchored : ι → Set α) (slice : α → β)
    (canonical : κ → Set β) (i : ι) (k : κ) :
    slice '' jointCell anchored slice canonical (i, k) =
      (slice '' anchored i) ∩ canonical k := by
  ext y
  constructor
  · rintro ⟨x, ⟨hxA, hxC⟩, rfl⟩
    exact ⟨⟨x, hxA, rfl⟩, hxC⟩
  · rintro ⟨⟨x, hxA, rfl⟩, hxC⟩
    exact ⟨x, ⟨hxA, hxC⟩, rfl⟩

/-- Refined image pieces retain every image-side property already valid on
an anchored child, including a caller-selected live-density floor domain. -/
theorem image_jointCell_subset_of_image_subset
    {α β ι κ : Type*} (anchored : ι → Set α) (slice : α → β)
    (canonical : κ → Set β) (domain : ι → Set β)
    (hdomain : ∀ i, slice '' anchored i ⊆ domain i) (i : ι) (k : κ) :
    slice '' jointCell anchored slice canonical (i, k) ⊆ domain i := by
  rw [image_jointCell_eq]
  exact (inter_subset_left.trans (hdomain i))

/-- If canonical pieces cover the old image of one anchored child, their
refined slice images reassemble exactly to that old image. -/
theorem iUnion_image_jointCell_fixed_left_eq
    {α β ι κ : Type*} (anchored : ι → Set α) (slice : α → β)
    (canonical : κ → Set β) (i : ι)
    (hcover : slice '' anchored i ⊆ ⋃ k, canonical k) :
    (⋃ k, slice '' jointCell anchored slice canonical (i, k)) =
      slice '' anchored i := by
  ext y
  constructor
  · intro hy
    rcases Set.mem_iUnion.mp hy with ⟨k, hyk⟩
    have : y ∈ (slice '' anchored i) ∩ canonical k := by
      rw [← image_jointCell_eq]
      exact hyk
    exact this.1
  · intro hy
    obtain ⟨k, hyk⟩ := Set.mem_iUnion.mp (hcover hy)
    apply Set.mem_iUnion.mpr
    refine ⟨k, ?_⟩
    rw [image_jointCell_eq]
    exact ⟨hy, hyk⟩

/-- The image-side reassembly theorem needs only image coverage.  It does not
assert a single canonical index contains the old anchored child. -/
theorem image_jointCell_subset_canonical
    {α β ι κ : Type*} (anchored : ι → Set α) (slice : α → β)
    (canonical : κ → Set β) (i : ι) (k : κ) :
    slice '' jointCell anchored slice canonical (i, k) ⊆ canonical k := by
  rw [image_jointCell_eq]
  exact inter_subset_right

end
end VPSP.G1_2ActualSliceJointRefinementImage20260924

#print axioms VPSP.G1_2ActualSliceJointRefinementImage20260924.image_jointCell_eq
#print axioms VPSP.G1_2ActualSliceJointRefinementImage20260924.image_jointCell_subset_of_image_subset
#print axioms VPSP.G1_2ActualSliceJointRefinementImage20260924.iUnion_image_jointCell_fixed_left_eq
