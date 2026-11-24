import Research.NoiseSelectedRectification.G1_2DirectionalAreaMonotoneLimit20260919

/-!
# Real-valued finite-area corollaries

The monotone directional area truncations admit a genuine real-valued limit
whenever the assembled `ENNReal` area is finite.  This file is measure-level:
it adds no geometric hypotheses beyond an upstream `tsum` assembly.
-/

namespace VPSP.G1_2FiniteAreaRealCorollary20260919

open MeasureTheory Set
open Filter Topology
open scoped ENNReal BigOperators

noncomputable section

/-- Finite assembled area forces every directional contribution to be finite. -/
theorem contribution_ne_top_of_assembledArea_ne_top
    (assembledArea : ℝ≥0∞) (contribution : ℕ → ℝ≥0∞)
    (hassembly : assembledArea = ∑' i, contribution i)
    (hfinite : assembledArea ≠ ∞) (i : ℕ) :
    contribution i ≠ ∞ := by
  apply ne_top_of_le_ne_top (show (∑' j, contribution j) ≠ ∞ by
    rw [← hassembly]
    exact hfinite)
  exact ENNReal.le_tsum i

/-- The finite truncations converge after applying `ENNReal.toReal` when the
assembled area is finite. -/
theorem range_subfamily_toReal_tendsto_assembledArea_toReal
    (assembledArea : ℝ≥0∞) (contribution : ℕ → ℝ≥0∞)
    (hassembly : assembledArea = ∑' i, contribution i)
    (hfinite : assembledArea ≠ ∞) :
    Tendsto
      (fun N : ℕ => (∑ i ∈ Finset.range N, contribution i).toReal)
      atTop (𝓝 assembledArea.toReal) := by
  have hsum := VPSP.G1_2DirectionalAreaMonotoneLimit20260919.range_subfamily_tendsto_assembled_area assembledArea contribution hassembly
  have hreal := (ENNReal.tendsto_toReal hfinite).comp hsum
  simpa [Function.comp_def] using hreal

/-- For finite assembled area, each finite truncation's real value is the sum
of the real-valued directional contributions. -/
theorem range_subfamily_toReal_eq_sum_toReal
    (assembledArea : ℝ≥0∞) (contribution : ℕ → ℝ≥0∞)
    (hassembly : assembledArea = ∑' i, contribution i)
    (hfinite : assembledArea ≠ ∞) (N : ℕ) :
    (∑ i ∈ Finset.range N, contribution i).toReal =
      ∑ i ∈ Finset.range N, (contribution i).toReal := by
  apply ENNReal.toReal_sum
  intro i hi
  exact contribution_ne_top_of_assembledArea_ne_top assembledArea contribution
    hassembly hfinite i

/-- The assembled finite area is the `ENNReal` tsum of directional real
contributions, after applying `toReal`. -/
theorem assembledArea_toReal_eq_tsum_toReal
    (assembledArea : ℝ≥0∞) (contribution : ℕ → ℝ≥0∞)
    (hassembly : assembledArea = ∑' i, contribution i)
    (hfinite : assembledArea ≠ ∞) :
    assembledArea.toReal = ∑' i, (contribution i).toReal := by
  rw [hassembly]
  exact ENNReal.tsum_toReal_eq (fun i =>
    contribution_ne_top_of_assembledArea_ne_top assembledArea contribution
      hassembly hfinite i)

end
end VPSP.G1_2FiniteAreaRealCorollary20260919

#print axioms VPSP.G1_2FiniteAreaRealCorollary20260919.contribution_ne_top_of_assembledArea_ne_top
#print axioms VPSP.G1_2FiniteAreaRealCorollary20260919.range_subfamily_toReal_tendsto_assembledArea_toReal
#print axioms VPSP.G1_2FiniteAreaRealCorollary20260919.range_subfamily_toReal_eq_sum_toReal
#print axioms VPSP.G1_2FiniteAreaRealCorollary20260919.assembledArea_toReal_eq_tsum_toReal
