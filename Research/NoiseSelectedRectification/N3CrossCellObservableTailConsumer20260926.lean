import Research.NoiseSelectedRectification.N3CrossCellMeasureTailConsumer20260926

/-!
# Observable consumer for an explicit cross-cell remainder

This module consumes the *source-measure* cross-cell remainder estimate from
`N3CrossCellMeasureTailConsumer`.  It bounds a nonnegative bounded observable
on a selected-cell complement.  The estimate remains entirely on the source
space: no physical image, Hausdorff/coarea transport, or density identification
is inferred.
-/
namespace VPSP.N3CrossCellObservableTailConsumer20260926

open Set MeasureTheory Filter Topology
open VPSP.P1StratifiedActualPosteriorLaw
open VPSP.N3CrossCellMeasureTailConsumer20260926
open scoped ENNReal BigOperators

variable {Source : Type*} [MeasurableSpace Source]

/-- A bounded nonnegative source observable inherits the gap plus cross-cell
remainder bound.  The observable need only be AEMeasurable on the selected
complement; the pointwise bound is stated globally in the ambient measure. -/
theorem setLIntegral_compl_cell_observable_le_gap_add_remainder
    (μ : Measure Source)
    (allocation : PhysicalTubeAllocation Source)
    (epsilon : ℝ) (n : ℕ) (gap : Set Source)
    (hgap : (⋃ i : ℕ, allocation.cell epsilon i)ᶜ ⊆ gap)
    (R : ℕ → ℝ≥0∞)
    (hR : ∑' m : ℕ, μ (allocation.cell epsilon m \ allocation.cell epsilon n) ≤ R n)
    (φ : Source → ℝ≥0∞) (B G : ℝ≥0∞)
    (hB : ∀ᵐ x ∂μ, φ x ≤ B)
    (hG : μ gap ≤ G) :
    (∫⁻ x in (Set.univ : Set Source) \ allocation.cell epsilon n, φ x ∂μ)
      ≤ B * (G + R n) := by
  have hφbound :
      (∫⁻ x in (Set.univ : Set Source) \ allocation.cell epsilon n, φ x ∂μ)
        ≤ ∫⁻ x in (Set.univ : Set Source) \ allocation.cell epsilon n, B ∂μ := by
    apply setLIntegral_mono_ae (Measurable.aemeasurable measurable_const)
    filter_upwards [hB] with x hx hxin
    exact hx
  have hcomp := measure_compl_cell_le_gap_add_remainder μ allocation epsilon n gap hgap R hR
  have hmass : μ ((Set.univ : Set Source) \ allocation.cell epsilon n) ≤ G + R n := by
    exact (hcomp.trans (add_le_add_left hG (R n)))
  calc
    (∫⁻ x in (Set.univ : Set Source) \ allocation.cell epsilon n, φ x ∂μ)
        ≤ B * μ ((Set.univ : Set Source) \ allocation.cell epsilon n) := by
          exact hφbound.trans (by rw [setLIntegral_const])
    _ ≤ B * (G + R n) := mul_le_mul_left' hmass B

/-- Eventual strict observable tail when the gap has finite mass and the
cross-cell remainder tends to zero.  The strictness requires a positive finite
observable bound, exactly as expected for a multiplicative estimate. -/
theorem eventually_setLIntegral_compl_cell_observable_lt
    (μ : Measure Source)
    (allocation : PhysicalTubeAllocation Source)
    (epsilon : ℝ) (gap : Set Source)
    (hgap : (⋃ i : ℕ, allocation.cell epsilon i)ᶜ ⊆ gap)
    (R : ℕ → ℝ≥0∞)
    (hRbound : ∀ n : ℕ,
      ∑' m : ℕ, μ (allocation.cell epsilon m \ allocation.cell epsilon n) ≤ R n)
    {δ : ℝ≥0∞} (hδ : 0 < δ)
    (hRzero : Filter.Tendsto R Filter.atTop (nhds 0))
    (φ : Source → ℝ≥0∞) (B G : ℝ≥0∞)
    (hGtop : G ≠ ∞)
    (hBtop : B ≠ ∞) (hBpos : 0 < B)
    (hBnd : ∀ᵐ x ∂μ, φ x ≤ B)
    (hG : μ gap ≤ G) :
    ∀ᶠ n : ℕ in atTop,
      (∫⁻ x in (Set.univ : Set Source) \ allocation.cell epsilon n, φ x ∂μ)
        < B * (G + δ) := by
  have hRsmall : ∀ᶠ n : ℕ in atTop, R n < δ := by
    exact (tendsto_order.1 hRzero).2 δ hδ
  filter_upwards [hRsmall] with n hn
  have hmain := setLIntegral_compl_cell_observable_le_gap_add_remainder
    μ allocation epsilon n gap hgap R (hRbound n) φ B G hBnd hG
  have hsum : G + R n < G + δ := ENNReal.add_lt_add_left hGtop hn
  have hmul : (G + R n) * B < (G + δ) * B :=
    ENNReal.mul_lt_mul_left hBpos.ne' hBtop hsum
  exact lt_of_le_of_lt hmain (by simpa [mul_comm] using hmul)

end VPSP.N3CrossCellObservableTailConsumer20260926

#print axioms VPSP.N3CrossCellObservableTailConsumer20260926.setLIntegral_compl_cell_observable_le_gap_add_remainder
#print axioms VPSP.N3CrossCellObservableTailConsumer20260926.eventually_setLIntegral_compl_cell_observable_lt
