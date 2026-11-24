import Mathlib

/-!
# Set-theoretic algebra for anchored/canonical joint refinement

This is a generic middleware atom.  Given an anchored family `A i`, a slice
map `f`, and a canonical family `C k`, it studies only the cross-cells
`A i ∩ f ⁻¹' C k`.  It provides their Borelness, disjointness and exact union
identity, hence countable measure reassembly.  In applications `f` may be an
actual zero slice, but this module supplies neither a canonical nonescape
hypothesis nor any particular canonical allocation.
-/

namespace VPSP.G1_2AnchoredCanonicalJointRefinementAlgebra20260924

open Set MeasureTheory

noncomputable section

/-- The `(anchored index, canonical index)` cell in a joint refinement. -/
def jointCell {α β ι κ : Type*} (anchored : ι → Set α) (slice : α → β)
    (canonical : κ → Set β) (p : ι × κ) : Set α :=
  anchored p.1 ∩ slice ⁻¹' canonical p.2

/-- Borel input cells and Borel slice preimages give Borel cross-cells. -/
theorem measurableSet_jointCell
    {α β ι κ : Type*} [MeasurableSpace α]
    (anchored : ι → Set α) (slice : α → β) (canonical : κ → Set β)
    (hanchored : ∀ i, MeasurableSet (anchored i))
    (hpullback : ∀ k, MeasurableSet (slice ⁻¹' canonical k)) (p : ι × κ) :
    MeasurableSet (jointCell anchored slice canonical p) := by
  exact (hanchored p.1).inter (hpullback p.2)

/-- Two independently disjoint input families yield a disjoint product-indexed
joint refinement. -/
theorem pairwiseDisjoint_jointCell
    {α β ι κ : Type*} (anchored : ι → Set α) (slice : α → β)
    (canonical : κ → Set β)
    (hanchored : Pairwise (Function.onFun Disjoint anchored))
    (hcanonical : Pairwise (Function.onFun Disjoint canonical)) :
    Pairwise (Function.onFun Disjoint (jointCell anchored slice canonical)) := by
  rintro ⟨i, k⟩ ⟨j, l⟩ hij
  by_cases hindex : i = j
  · subst j
    have hkl : k ≠ l := by
      intro hkl
      exact hij (Prod.ext rfl hkl)
    exact (Disjoint.preimage slice (hcanonical hkl)).mono
      (inter_subset_right) (inter_subset_right)
  · exact (hanchored hindex).mono (inter_subset_left) (inter_subset_left)

/-- Exact set reassembly: the cross-cells cover precisely the anchored union
intersected with the slice-preimage of the canonical union. -/
theorem iUnion_jointCell_eq
    {α β ι κ : Type*} (anchored : ι → Set α) (slice : α → β)
    (canonical : κ → Set β) :
    (⋃ p : ι × κ, jointCell anchored slice canonical p) =
      (⋃ i, anchored i) ∩ slice ⁻¹' (⋃ k, canonical k) := by
  ext x
  simp [jointCell, exists_and_left]

/-- Reassembly inside one fixed anchored cell.  This is the form needed before
one can compare a single anchored slice-area certificate to its canonical
subcells. -/
theorem iUnion_jointCell_fixed_left_eq
    {α β ι κ : Type*} (anchored : ι → Set α) (slice : α → β)
    (canonical : κ → Set β) (i : ι) :
    (⋃ k, jointCell anchored slice canonical (i, k)) =
      anchored i ∩ slice ⁻¹' (⋃ k, canonical k) := by
  ext x
  simp [jointCell, exists_and_left]

/-- If canonical pieces cover the image of one anchored cell, its cross-cells
reassemble exactly to that cell. -/
theorem iUnion_jointCell_fixed_left_eq_anchored
    {α β ι κ : Type*} (anchored : ι → Set α) (slice : α → β)
    (canonical : κ → Set β) (i : ι)
    (hcover : anchored i ⊆ slice ⁻¹' (⋃ k, canonical k)) :
    (⋃ k, jointCell anchored slice canonical (i, k)) = anchored i := by
  rw [iUnion_jointCell_fixed_left_eq]
  exact inter_eq_left.mpr hcover

/-- If the canonical family covers the image of the anchored union, the joint
refinement reassembles exactly to the anchored union. -/
theorem iUnion_jointCell_eq_iUnion_anchored
    {α β ι κ : Type*} (anchored : ι → Set α) (slice : α → β)
    (canonical : κ → Set β)
    (hcover : (⋃ i, anchored i) ⊆ slice ⁻¹' (⋃ k, canonical k)) :
    (⋃ p : ι × κ, jointCell anchored slice canonical p) = ⋃ i, anchored i := by
  rw [iUnion_jointCell_eq]
  exact inter_eq_left.mpr hcover

/-- Countable measure reassembly for the cross-cells.  This is applicable to
area or charge only after both have been represented by one measure on the
same tangent domain. -/
theorem measure_iUnion_jointCell
    {α β ι κ : Type*} [MeasurableSpace α] [Countable ι] [Countable κ]
    (μ : Measure α) (anchored : ι → Set α) (slice : α → β)
    (canonical : κ → Set β)
    (hanchored : ∀ i, MeasurableSet (anchored i))
    (hpullback : ∀ k, MeasurableSet (slice ⁻¹' canonical k))
    (hdisjointAnchored : Pairwise (Function.onFun Disjoint anchored))
    (hdisjointCanonical : Pairwise (Function.onFun Disjoint canonical)) :
    μ ((⋃ i, anchored i) ∩ slice ⁻¹' (⋃ k, canonical k)) =
      ∑' p : ι × κ, μ (jointCell anchored slice canonical p) := by
  rw [← iUnion_jointCell_eq]
  exact measure_iUnion (pairwiseDisjoint_jointCell anchored slice canonical
    hdisjointAnchored hdisjointCanonical)
    (measurableSet_jointCell anchored slice canonical hanchored hpullback)

/-- A covered anchored allocation has exactly the sum of its cross-cell
measures. -/
theorem measure_iUnion_jointCell_eq_measure_iUnion_anchored
    {α β ι κ : Type*} [MeasurableSpace α] [Countable ι] [Countable κ]
    (μ : Measure α) (anchored : ι → Set α) (slice : α → β)
    (canonical : κ → Set β)
    (hanchored : ∀ i, MeasurableSet (anchored i))
    (hpullback : ∀ k, MeasurableSet (slice ⁻¹' canonical k))
    (hdisjointAnchored : Pairwise (Function.onFun Disjoint anchored))
    (hdisjointCanonical : Pairwise (Function.onFun Disjoint canonical))
    (hcover : (⋃ i, anchored i) ⊆ slice ⁻¹' (⋃ k, canonical k)) :
    μ (⋃ i, anchored i) = ∑' p : ι × κ, μ (jointCell anchored slice canonical p) := by
  rw [← iUnion_jointCell_eq_iUnion_anchored anchored slice canonical hcover]
  exact measure_iUnion (pairwiseDisjoint_jointCell anchored slice canonical
    hdisjointAnchored hdisjointCanonical)
    (measurableSet_jointCell anchored slice canonical hanchored hpullback)

/-- Countable measure reassembly within one anchored cell.  Unlike the global
version, this only needs canonical disjointness. -/
theorem measure_iUnion_jointCell_fixed_left
    {α β ι κ : Type*} [MeasurableSpace α] [Countable κ]
    (μ : Measure α) (anchored : ι → Set α) (slice : α → β)
    (canonical : κ → Set β) (i : ι)
    (hanchored : MeasurableSet (anchored i))
    (hpullback : ∀ k, MeasurableSet (slice ⁻¹' canonical k))
    (hdisjointCanonical : Pairwise (Function.onFun Disjoint canonical)) :
    μ (anchored i ∩ slice ⁻¹' (⋃ k, canonical k)) =
      ∑' k, μ (jointCell anchored slice canonical (i, k)) := by
  rw [← iUnion_jointCell_fixed_left_eq]
  apply measure_iUnion
  · intro k l hkl
    exact (Disjoint.preimage slice (hdisjointCanonical hkl)).mono
      (inter_subset_right) (inter_subset_right)
  · intro k
    exact hanchored.inter (hpullback k)

end
end VPSP.G1_2AnchoredCanonicalJointRefinementAlgebra20260924

#print axioms VPSP.G1_2AnchoredCanonicalJointRefinementAlgebra20260924.pairwiseDisjoint_jointCell
#print axioms VPSP.G1_2AnchoredCanonicalJointRefinementAlgebra20260924.iUnion_jointCell_eq
#print axioms VPSP.G1_2AnchoredCanonicalJointRefinementAlgebra20260924.measure_iUnion_jointCell
