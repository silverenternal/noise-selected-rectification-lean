import Research.NoiseSelectedRectification.N3CrossCellObservableToRealTail20260926
import Research.NoiseSelectedRectification.N3RatioVanishingNumerator20260926

/-!
# Cross-cell observable ratio consumer

The real-valued cross-cell observable tail is now consumed by the elementary
positive-denominator ratio middleware.  This is a genuine interface theorem:
it turns the `toReal` tail supplied by
`N3CrossCellObservableToRealTail20260926` into a vanishing normalized ratio.
All gap, allocation, and denominator hypotheses remain explicit callers; no
physical image or Hausdorff/coarea transport is inferred.
-/
namespace VPSP.N3CrossCellObservableRatioConsumer20260926

open Set MeasureTheory Filter Topology
open VPSP.P1StratifiedActualPosteriorLaw
open VPSP.N3CrossCellObservableToRealTail20260926
open VPSP.N3RatioVanishingNumerator20260926
open scoped ENNReal BigOperators

variable {Source : Type*} [MeasurableSpace Source]

/-- A null promoted gap and a vanishing cross-cell budget give a vanishing
    normalized real observable tail whenever the comparison denominator tends
    to a strictly positive limit. -/
theorem tendsto_toReal_compl_cell_observable_div_zero_of_null_gap
    (μ : Measure Source)
    (allocation : PhysicalTubeAllocation Source)
    (epsilon : ℝ) (gap : Set Source)
    (hgap : (⋃ i : ℕ, allocation.cell epsilon i)ᶜ ⊆ gap)
    (R : ℕ → ℝ≥0∞)
    (hRbound : ∀ n : ℕ, ∑' m : ℕ, μ (allocation.cell epsilon m \ allocation.cell epsilon n) ≤ R n)
    (hRtop : ∀ n : ℕ, R n ≠ ∞)
    (hRzero : Tendsto R atTop (𝓝 0))
    (hgapzero : μ gap = 0)
    (φ : Source → ℝ≥0∞) (B : ℝ≥0∞)
    (hBtop : B ≠ ∞)
    (hBnd : ∀ᵐ x ∂μ, φ x ≤ B)
    (den : ℕ → ℝ) (D : ℝ)
    (hden : Tendsto den atTop (𝓝 D)) (hD : 0 < D) :
    Tendsto
      (fun n : ℕ =>
        ENNReal.toReal
          (∫⁻ x in (Set.univ : Set Source) \ allocation.cell epsilon n, φ x ∂μ) /
          den n)
      atTop (𝓝 0) := by
  apply tendsto_div_zero_of_tendsto_zero_of_tendsto_pos
    (fun n : ℕ => ENNReal.toReal
      (∫⁻ x in (Set.univ : Set Source) \ allocation.cell epsilon n, φ x ∂μ))
    den D
  · exact tendsto_toReal_compl_cell_observable_zero_of_null_gap
      μ allocation epsilon gap hgap R hRbound hRtop hRzero hgapzero φ B
      hBtop hBnd
  · exact hden
  · exact hD

end VPSP.N3CrossCellObservableRatioConsumer20260926

#print axioms VPSP.N3CrossCellObservableRatioConsumer20260926.tendsto_toReal_compl_cell_observable_div_zero_of_null_gap
