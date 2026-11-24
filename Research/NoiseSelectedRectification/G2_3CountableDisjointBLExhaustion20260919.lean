import Research.NoiseSelectedRectification.G2_3FiniteDisjointBLComposition20260919

/-!
# G2-3 countable disjoint exhaustion and BL convergence

A countable pairwise-disjoint measurable family whose union exhausts a finite
probability law yields BL convergence of its finite truncations.  This is a
measure-level bridge only: no NSR-S ownership or source identification is used.
-/

namespace VPSP.G2_3CountableDisjointBLExhaustion20260919

open Filter MeasureTheory Set Topology
open VPSP.P1StratifiedTaggedPosteriorLaw

noncomputable section

theorem tendsto_countable_disjoint_exhaustion_head_mass
    {X : Type*} [MeasurableSpace X]
    {law : Measure X} [IsFiniteMeasure law]
    {piece : ℕ → Set X}
    (hdisj : Pairwise (Function.onFun Disjoint piece))
    (hmeas : ∀ i, MeasurableSet (piece i))
    (hexhaust : law (⋃ i, piece i) = law Set.univ) :
    Tendsto (fun n => law (⋃ i ∈ Finset.range n, piece i)) atTop
      (𝓝 (law Set.univ)) := by
  let A : ℕ → Set X := fun n => ⋃ i ∈ Finset.range n, piece i
  have hmono : Monotone A := by
    intro m n hmn x hx
    rcases Set.mem_iUnion.mp hx with ⟨i, hxi⟩
    rcases Set.mem_iUnion.mp hxi with ⟨hi, hxi⟩
    exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨
      Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hi) hmn), hxi⟩⟩
  have hlim := MeasureTheory.tendsto_measure_iUnion_atTop (μ := law) hmono
  have hAi : (⋃ n, A n) = ⋃ i, piece i := by
    ext x
    constructor
    · intro hx
      rcases Set.mem_iUnion.mp hx with ⟨n, hn⟩
      rcases Set.mem_iUnion.mp hn with ⟨i, hi⟩
      rcases Set.mem_iUnion.mp hi with ⟨hin, hxi⟩
      exact Set.mem_iUnion.mpr ⟨i, hxi⟩
    · intro hx
      rcases Set.mem_iUnion.mp hx with ⟨i, hxi⟩
      exact Set.mem_iUnion.mpr ⟨i + 1, Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_self i), hxi⟩⟩⟩
  rw [hAi, hexhaust] at hlim
  simpa [A, Function.comp_def] using hlim

end
end VPSP.G2_3CountableDisjointBLExhaustion20260919

#print axioms VPSP.G2_3CountableDisjointBLExhaustion20260919.tendsto_countable_disjoint_exhaustion_head_mass
