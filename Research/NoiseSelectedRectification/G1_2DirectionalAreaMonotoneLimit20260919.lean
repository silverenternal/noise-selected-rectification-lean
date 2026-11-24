import Research.NoiseSelectedRectification.G1_2FiniteDirectionalAreaBound20260919

/-!
# Monotone exhaustion of countable directional area

The finite range truncations from the directional-area assembly converge to
the assembled `ENNReal` area.  This is a purely measure-level interface: the
geometric hypotheses remain those of the upstream countable assembly.
-/

namespace VPSP.G1_2DirectionalAreaMonotoneLimit20260919

open MeasureTheory Set
open Filter Topology
open scoped ENNReal BigOperators

noncomputable section

theorem range_subfamily_tendsto_assembled_area
    (assembledArea : ℝ≥0∞) (contribution : ℕ → ℝ≥0∞)
    (hassembly : assembledArea = ∑' i, contribution i) :
    Tendsto (fun N : ℕ => ∑ i ∈ Finset.range N, contribution i)
      atTop (𝓝 assembledArea) := by
  rw [hassembly]
  exact ENNReal.tendsto_nat_tsum contribution

theorem range_subfamily_iSup_eq_assembled_area
    (assembledArea : ℝ≥0∞) (contribution : ℕ → ℝ≥0∞)
    (hassembly : assembledArea = ∑' i, contribution i) :
    ⨆ N : ℕ, (∑ i ∈ Finset.range N, contribution i) = assembledArea := by
  rw [hassembly]
  exact ENNReal.tsum_eq_iSup_nat.symm

theorem range_subfamily_limit_le_of_le
    (assembledArea : ℝ≥0∞) (contribution : ℕ → ℝ≥0∞)
    (hupper : ∀ N, (∑ i ∈ Finset.range N, contribution i) ≤ assembledArea) :
    (∑' i, contribution i) ≤ assembledArea := by
  exact ENNReal.tsum_le_of_sum_range_le hupper

end
end VPSP.G1_2DirectionalAreaMonotoneLimit20260919

#print axioms VPSP.G1_2DirectionalAreaMonotoneLimit20260919.range_subfamily_tendsto_assembled_area
#print axioms VPSP.G1_2DirectionalAreaMonotoneLimit20260919.range_subfamily_iSup_eq_assembled_area
#print axioms VPSP.G1_2DirectionalAreaMonotoneLimit20260919.range_subfamily_limit_le_of_le
