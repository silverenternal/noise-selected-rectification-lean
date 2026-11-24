import Research.NoiseSelectedRectification.P2NSRSPhysicalMajorant

/-!
# Finite compact-head specialization of the normalized physical tail

This is a bookkeeping bridge for the second-stage physical `Spec`: the common
finite normalized tail head supplied by the majorant theorem has a compact
union when the individual `Spec` cells are compact.  The compactness premise
is kept explicit, since the current allocation API certifies measurability but
does not make generic cells compact.  No physical image or coarea transport is
inferred here.
-/
namespace VPSP.N2FiniteCompactHeadUniformTail20260926

open Set MeasureTheory
open scoped ENNReal BigOperators
open VPSP.P2NSRSPhysicalMajorant

noncomputable section

theorem exists_finset_uniform_normalized_tail_lt_and_compact_head
    {X ι : Type*} [MeasurableSpace X] [TopologicalSpace X] [Countable ι]
    {μ : Measure X} {S : Set X} {g : ℝ → X → ℝ≥0∞}
    {ownerMass : ι → ℝ≥0∞} {profileScale : ℝ → ℝ≥0∞}
    (P : Spec μ S g ownerMass profileScale)
    (E : ℝ → ι → Set X)
    (hE : ∀ ε, 0 < ε → ε < P.epsilonMax → ∀ i, E ε i ⊆ P.cell i)
    (hcompact : ∀ i, IsCompact (P.cell i))
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ head : Finset ι,
      IsCompact (⋃ i ∈ head, P.cell i) ∧
      (∀ ε, 0 < ε → ε < P.epsilonMax →
        (∑' i : {i // i ∉ head},
          ∫⁻ x, g ε x / profileScale ε ∂μ.restrict (E ε i)) < δ) := by
  obtain ⟨head, htail⟩ := exists_finset_uniform_normalized_tail_lt P E hE hδ
  refine ⟨head, ?_, htail⟩
  exact head.isCompact_biUnion (fun i hi => hcompact i)

end
end VPSP.N2FiniteCompactHeadUniformTail20260926

#print axioms VPSP.N2FiniteCompactHeadUniformTail20260926.exists_finset_uniform_normalized_tail_lt_and_compact_head
