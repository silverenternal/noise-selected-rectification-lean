import Research.NoiseSelectedRectification.N2AffineWeightedTailBudget20260926

/-!
# Compact finite heads with a bounded physical weight

This is a small consumer of the two existing N2 interfaces.  A common finite
head simultaneously has compact cell union and arbitrarily small *weighted*
normalized physical tail, provided the normalized restricted likelihood is
dominated by the same `Spec` envelope.  The domination and compactness
certificates remain caller hypotheses; this theorem does not identify a
physical image or prove Hausdorff/coarea transport.
-/
namespace VPSP.N2FiniteCompactWeightedHeadTail20260926

open Set MeasureTheory
open scoped ENNReal BigOperators
open VPSP.P2NSRSPhysicalMajorant
open VPSP.N2AffineWeightedTailBudget20260926
open VPSP.N2FiniteCompactHeadUniformTail20260926

noncomputable section

theorem exists_finset_compact_head_uniform_weighted_normalized_tail_lt
    {X ι : Type*} [MeasurableSpace X] [TopologicalSpace X] [Countable ι]
    {μ : Measure X} {S : Set X} {g : ℝ → X → ℝ≥0∞}
    {ownerMass : ι → ℝ≥0∞} {profileScale : ℝ → ℝ≥0∞}
    (P : Spec μ S g ownerMass profileScale)
    (E : ℝ → ι → Set X)
    (_hE : ∀ ε, 0 < ε → ε < P.epsilonMax → ∀ i, E ε i ⊆ P.cell i)
    (hcompact : ∀ i, IsCompact (P.cell i))
    (weight : ι → ℝ≥0∞) (C δ : ℝ≥0∞)
    (hweight : ∀ i, weight i ≤ C) (hC : C ≠ ∞) (hδ : 0 < δ)
    (hdom : ∀ ε, 0 < ε → ε < P.epsilonMax → ∀ i,
      (∫⁻ x, g ε x / profileScale ε ∂μ.restrict (E ε i)) ≤
        allocatedMass P i) :
    ∃ head : Finset ι,
      IsCompact (⋃ i ∈ head, P.cell i) ∧
      (∀ ε, 0 < ε → ε < P.epsilonMax →
        (∑' i : {i // i ∉ head},
          weight (i : ι) *
            (∫⁻ x, g ε x / profileScale ε ∂μ.restrict (E ε (i : ι)))) < δ) := by
  let A := {ε : ℝ // 0 < ε ∧ ε < P.epsilonMax}
  obtain ⟨head, htail⟩ := exists_finset_uniform_bounded_weighted_restricted_tail_lt
    P weight C δ hweight hC hδ
    (f := fun ε : A => fun i =>
      ∫⁻ x, g (ε : ℝ) x / profileScale (ε : ℝ) ∂μ.restrict (E (ε : ℝ) i))
    (fun ε i => hdom (ε : ℝ) ε.property.1 ε.property.2 i)
  refine ⟨head, ?_, ?_⟩
  · exact head.isCompact_biUnion (fun i hi => hcompact i)
  · intro ε hε hsmall
    exact htail ⟨ε, ⟨hε, hsmall⟩⟩

end
end VPSP.N2FiniteCompactWeightedHeadTail20260926

#print axioms VPSP.N2FiniteCompactWeightedHeadTail20260926.exists_finset_compact_head_uniform_weighted_normalized_tail_lt
