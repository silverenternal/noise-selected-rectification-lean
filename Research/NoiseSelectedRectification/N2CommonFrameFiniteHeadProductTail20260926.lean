import Research.NoiseSelectedRectification.N2CommonFrameCompactCoreFiniteTube20260926

/-! Product-measure tail bound for a disjoint selected allocation once an
initial head owns a normal tube over a compact tangent core. -/

namespace VPSP.N2CommonFrameFiniteHeadProductTail20260926

open Set MeasureTheory
open VPSP.N2CommonFrameCompactCoreFiniteTube20260926

variable {A T : Type*}
  [MeasurableSpace A] [MeasurableSpace T]
  (μ : Measure A) (ν : Measure T) [SFinite ν]

/-- Later cells can carry mass only in the normal or tangent tail. This
requires no same-cell tangent projection control. -/
theorem measure_later_cells_le_product_tails
    (C : ℕ → Set (A × T))
    (hdis : Pairwise (Function.onFun Disjoint C))
    (N : ℕ) (V : Set A) (K : Set T)
    (howned : V ×ˢ K ⊆ ⋃ k ∈ Finset.range N, C k) :
    (μ.prod ν) (⋃ n ≥ N, C n) ≤
      μ Vᶜ * ν Set.univ + μ Set.univ * ν Kᶜ := by
  have havoid := later_disjoint_cells_avoid_initial_tube C hdis N
    (V ×ˢ K) howned
  have hsplit : (V ×ˢ K)ᶜ ⊆
      (Vᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ Kᶜ) := by
    rintro ⟨a, t⟩ h
    by_cases ha : a ∈ V
    · right
      refine ⟨Set.mem_univ _, ?_⟩
      intro ht
      exact h ⟨ha, ht⟩
    · left
      exact ⟨ha, Set.mem_univ _⟩
  calc
    (μ.prod ν) (⋃ n ≥ N, C n) ≤ (μ.prod ν) ((V ×ˢ K)ᶜ) :=
      measure_mono havoid
    _ ≤ (μ.prod ν) ((Vᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ Kᶜ)) :=
      measure_mono hsplit
    _ ≤ (μ.prod ν) (Vᶜ ×ˢ Set.univ) +
        (μ.prod ν) (Set.univ ×ˢ Kᶜ) := measure_union_le _ _
    _ = μ Vᶜ * ν Set.univ + μ Set.univ * ν Kᶜ := by
      rw [Measure.prod_prod, Measure.prod_prod]

end VPSP.N2CommonFrameFiniteHeadProductTail20260926

#print axioms VPSP.N2CommonFrameFiniteHeadProductTail20260926.measure_later_cells_le_product_tails
