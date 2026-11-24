import Research.NoiseSelectedRectification.N3CrossCellObservableTailConsumer20260926

/-!
# Real-valued cemetery tail consumer

The source-space observable consumer is ENNReal-valued.  This adapter supplies
its exact interface to ratio/BL middleware: when the promoted gap is null and
the cross-cell remainder has a finite vanishing budget, the `toReal` observable
complement tends to zero.  The physical image and allocation hypotheses remain
callers; this is only an ENNReal-to-real analytic bridge.
-/
namespace VPSP.N3CrossCellObservableToRealTail20260926

open Set MeasureTheory Filter Topology
open VPSP.P1StratifiedActualPosteriorLaw
open VPSP.N3CrossCellObservableTailConsumer20260926
open scoped ENNReal BigOperators

variable {Source : Type*} [MeasurableSpace Source]

 theorem tendsto_toReal_compl_cell_observable_zero_of_null_gap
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
    (hBnd : ∀ᵐ x ∂μ, φ x ≤ B) :
    Tendsto
      (fun n : ℕ => ENNReal.toReal
        (∫⁻ x in (Set.univ : Set Source) \ allocation.cell epsilon n, φ x ∂μ))
      atTop (𝓝 0) := by
  have hbound : ∀ n : ℕ,
      (∫⁻ x in (Set.univ : Set Source) \ allocation.cell epsilon n, φ x ∂μ)
        ≤ B * R n := by
    intro n
    have h := setLIntegral_compl_cell_observable_le_gap_add_remainder
      μ allocation epsilon n gap hgap R (hRbound n) φ B 0 hBnd
      (by simp [hgapzero])
    simpa using h
  have hrealbound : ∀ n : ℕ,
      ENNReal.toReal
        (∫⁻ x in (Set.univ : Set Source) \ allocation.cell epsilon n, φ x ∂μ)
      ≤ B.toReal * (R n).toReal := by
    intro n
    have htop : (∫⁻ x in (Set.univ : Set Source) \ allocation.cell epsilon n, φ x ∂μ) ≠ ∞ := by
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hBtop (hRtop n)) (hbound n)
    have hm := ENNReal.toReal_mono (ENNReal.mul_ne_top hBtop (hRtop n)) (hbound n)
    rw [ENNReal.toReal_mul] at hm
    exact hm
  have hRreal : Tendsto (fun n : ℕ => (R n).toReal) atTop (𝓝 0) := by
    have h := (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞)).comp hRzero
    change Tendsto (ENNReal.toReal ∘ R) atTop (𝓝 0)
    exact h
  have hprod : Tendsto (fun n : ℕ => B.toReal * (R n).toReal) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul hRreal)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    hprod
    (Filter.Eventually.of_forall (fun n => ENNReal.toReal_nonneg))
    (Filter.Eventually.of_forall hrealbound)

end VPSP.N3CrossCellObservableToRealTail20260926

#print axioms VPSP.N3CrossCellObservableToRealTail20260926.tendsto_toReal_compl_cell_observable_zero_of_null_gap
