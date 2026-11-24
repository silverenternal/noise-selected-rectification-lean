import Research.NoiseSelectedRectification.N3CellComplementGapSplit20260926

/-!
# Cross-cell measure tail consumer

The cell-complement split becomes a quantitative consumer once a caller supplies
an estimate for the cross-cell remainder.  This file derives the actual
measure inequality by outer-measure subadditivity; it does not assume that a
whole-region gap controls a cell complement.  A separate bound on the
cross-cell tsum remains explicit in the interface.
-/
namespace VPSP.N3CrossCellMeasureTailConsumer20260926

open Set MeasureTheory Filter Topology
open VPSP.P1StratifiedActualPosteriorLaw
open VPSP.N3CellComplementGapSplit20260926
open scoped ENNReal BigOperators

variable {Source : Type*} [MeasurableSpace Source]

/-- Quantitative form of the gap/cross-cell split. -/
theorem measure_compl_cell_le_gap_add_cross_tsum
    (μ : Measure Source)
    (allocation : PhysicalTubeAllocation Source)
    (epsilon : ℝ) (n : ℕ) (gap : Set Source)
    (hgap : (⋃ i : ℕ, allocation.cell epsilon i)ᶜ ⊆ gap) :
    μ ((Set.univ : Set Source) \ allocation.cell epsilon n) ≤
      μ gap + ∑' m : ℕ, μ (allocation.cell epsilon m \ allocation.cell epsilon n) := by
  apply le_trans (measure_mono
    (compl_cell_subset_gap_union_iUnion_cross_cells allocation epsilon n gap hgap))
  apply le_trans (measure_union_le gap
    (⋃ m : ℕ, allocation.cell epsilon m \ allocation.cell epsilon n))
  simpa [add_comm] using
    (add_le_add_left (measure_iUnion_le (μ := μ) (fun m : ℕ =>
      allocation.cell epsilon m \ allocation.cell epsilon n)) (μ gap))

/-- If a caller controls the cross-cell tsum by `R n`, the complement inherits
that control with the promoted gap mass as an additive floor. -/
theorem measure_compl_cell_le_gap_add_remainder
    (μ : Measure Source)
    (allocation : PhysicalTubeAllocation Source)
    (epsilon : ℝ) (n : ℕ) (gap : Set Source)
    (hgap : (⋃ i : ℕ, allocation.cell epsilon i)ᶜ ⊆ gap)
    (R : ℕ → ℝ≥0∞)
    (hR : ∑' m : ℕ, μ (allocation.cell epsilon m \ allocation.cell epsilon n) ≤ R n) :
    μ ((Set.univ : Set Source) \ allocation.cell epsilon n) ≤ μ gap + R n := by
  calc
    μ ((Set.univ : Set Source) \ allocation.cell epsilon n) ≤
        μ gap + ∑' m : ℕ, μ (allocation.cell epsilon m \ allocation.cell epsilon n) :=
      measure_compl_cell_le_gap_add_cross_tsum μ allocation epsilon n gap hgap
    _ ≤ μ gap + R n := by simpa [add_comm] using (add_le_add_left hR (μ gap))

/-- Eventual cell-complement control from a uniform gap bound and a vanishing
cross-cell remainder.  The conclusion is deliberately a measure statement;
it does not identify the physical image or prove a transport theorem. -/
theorem eventually_measure_compl_cell_lt
    (μ : Measure Source)
    (allocation : PhysicalTubeAllocation Source)
    (epsilon : ℝ) (gap : Set Source)
    (hgap : (⋃ i : ℕ, allocation.cell epsilon i)ᶜ ⊆ gap)
    (G : ℝ≥0∞) (hGtop : G ≠ ∞) (hG : μ gap ≤ G)
    (R : ℕ → ℝ≥0∞)
    (hRbound : ∀ n : ℕ,
      ∑' m : ℕ, μ (allocation.cell epsilon m \ allocation.cell epsilon n) ≤ R n)
    {δ : ℝ≥0∞} (hδ : 0 < δ)
    (hRzero : Filter.Tendsto R Filter.atTop (nhds 0)) :
    ∀ᶠ n : ℕ in atTop, μ ((Set.univ : Set Source) \ allocation.cell epsilon n) < G + δ := by
  have hRsmall : ∀ᶠ n : ℕ in atTop, R n < δ := by
    have h := (tendsto_order.1 hRzero).2 δ hδ
    exact h
  filter_upwards [hRsmall] with n hn
  have hmain := measure_compl_cell_le_gap_add_remainder μ allocation epsilon n gap hgap R
    (hRbound n)
  have hgapR : μ gap + R n ≤ G + R n := by
    simpa [add_comm] using (add_le_add_left hG (R n))
  exact lt_of_le_of_lt (hmain.trans hgapR) (ENNReal.add_lt_add_left hGtop hn)

end VPSP.N3CrossCellMeasureTailConsumer20260926

#print axioms VPSP.N3CrossCellMeasureTailConsumer20260926.measure_compl_cell_le_gap_add_cross_tsum
#print axioms VPSP.N3CrossCellMeasureTailConsumer20260926.measure_compl_cell_le_gap_add_remainder
#print axioms VPSP.N3CrossCellMeasureTailConsumer20260926.eventually_measure_compl_cell_lt
