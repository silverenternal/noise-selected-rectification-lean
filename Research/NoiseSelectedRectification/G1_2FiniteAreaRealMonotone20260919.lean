import Research.NoiseSelectedRectification.G1_2FiniteAreaRealCorollary20260919
namespace VPSP.G1_2FiniteAreaRealMonotone20260919
open MeasureTheory Set
open Filter Topology
open scoped ENNReal BigOperators
noncomputable section
 theorem range_subfamily_toReal_monotone
    (assembledArea : ℝ≥0∞) (contribution : ℕ → ℝ≥0∞)
    (hassembly : assembledArea = ∑' i, contribution i)
    (hfinite : assembledArea ≠ ∞) :
    Monotone (fun N : ℕ => (∑ i ∈ Finset.range N, contribution i).toReal) := by
  intro m n hmn
  apply ENNReal.toReal_mono
  · apply ne_top_of_le_ne_top hfinite
    rw [hassembly]
    exact ENNReal.sum_le_tsum (Finset.range n)
  · exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr hmn)

 theorem range_subfamily_toReal_monotone_limit
    (assembledArea : ℝ≥0∞) (contribution : ℕ → ℝ≥0∞)
    (hassembly : assembledArea = ∑' i, contribution i)
    (hfinite : assembledArea ≠ ∞) :
    Monotone (fun N : ℕ => (∑ i ∈ Finset.range N, contribution i).toReal) ∧
      Tendsto (fun N : ℕ => (∑ i ∈ Finset.range N, contribution i).toReal)
        atTop (𝓝 assembledArea.toReal) := by
  exact ⟨range_subfamily_toReal_monotone assembledArea contribution hassembly hfinite,
    VPSP.G1_2FiniteAreaRealCorollary20260919.range_subfamily_toReal_tendsto_assembledArea_toReal
      assembledArea contribution hassembly hfinite⟩
end
end VPSP.G1_2FiniteAreaRealMonotone20260919
#print axioms VPSP.G1_2FiniteAreaRealMonotone20260919.range_subfamily_toReal_monotone
