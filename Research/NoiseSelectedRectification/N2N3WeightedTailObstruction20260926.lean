import Research.NoiseSelectedRectification.N2AffineWeightedPhysicalTail20260926
import Research.NoiseSelectedRectification.N3DiracExplicitTestConsequence20260926
namespace VPSP.N2N3WeightedTailObstruction20260926
open Set MeasureTheory Filter Topology
open scoped ENNReal BigOperators
/-- A vanishing weighted tail certificate alone carries no information about an
    unrelated cemetery observable.  This obstruction forces an explicit
    reassembly/identification hypothesis before N2 tails can feed N3 limits. -/
theorem weighted_tail_does_not_force_cemetery_limit :
    (∀ δ : ℝ≥0∞, 0 < δ → ∃ head : Finset ℕ,
      (∑' n : {n // n ∉ head}, (0 : ℝ≥0∞)) < δ) ∧
      ¬ Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
  constructor
  · intro δ hδ
    refine ⟨∅, ?_⟩
    simp [hδ]
  · intro h
    have hconst : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) :=
      tendsto_const_nhds
    have heq : (1 : ℝ) = 0 := tendsto_nhds_unique hconst h
    norm_num at heq
end VPSP.N2N3WeightedTailObstruction20260926
#print axioms VPSP.N2N3WeightedTailObstruction20260926.weighted_tail_does_not_force_cemetery_limit
