import Research.NoiseSelectedRectification.P1FiniteNormalIntrinsicBudget
import Research.NoiseSelectedRectification.P1TwoScalePosteriorAssembly

/-!
# Two-scale assembly for a countable finite-normal atlas

The finite-rank local/COV construction supplies an actual allocated chart
tail.  This module makes it a valid input to the existing two-scale posterior
numerator theorem.  No finite-head limit or complement estimate is invented:
those remain explicit hypotheses of the final statement.
-/

namespace VPSP.P1FiniteNormalTwoScaleAssembly

open Filter Topology
open VPSP.P1CountableFiniteNormalTubeMass
open VPSP.P1FiniteNormalIntrinsicBudget
open VPSP.P1TwoScalePosteriorAssembly

noncomputable section

variable {G : Type*} [NormedAddCommGroup G]

/-- The literal tail of least-index allocated, scale-normalized masses. -/
def rescaledAllocatedChartTail {q : ℕ}
    (data : CountableFiniteNormalTubeData (G := G) q) (epsilon : ℝ) (N : ℕ) : ℝ :=
  ∑' i : ℕ, rescaledAllocatedChartMass data epsilon (i + N)

/-- The matching noise-independent geometric tail. -/
def scaleFreeChartBudgetTail {q : ℕ}
    (data : CountableFiniteNormalTubeData (G := G) q) (N : ℕ) : ℝ :=
  ∑' i : ℕ, scaleFreeChartBudget data (i + N)

private theorem tendsto_tsum_nat_add_of_summable (f : ℕ → ℝ) (hf : Summable f) :
    Tendsto (fun N : ℕ => ∑' i : ℕ, f (i + N)) atTop (𝓝 0) := by
  have hpartial : Tendsto (fun N : ℕ => ∑ i ∈ Finset.range N, f i)
      atTop (𝓝 (∑' i : ℕ, f i)) :=
    hf.hasSum.tendsto_sum_nat
  have hconstant : Tendsto (fun _ : ℕ => ∑' i : ℕ, f i)
      atTop (𝓝 (∑' i : ℕ, f i)) := tendsto_const_nhds
  have hdifference : Tendsto (fun N : ℕ =>
      (∑' i : ℕ, f i) - ∑ i ∈ Finset.range N, f i) atTop (𝓝 0) := by
    simpa using hconstant.sub hpartial
  apply hdifference.congr'
  filter_upwards with N
  have hsplit := hf.sum_add_tsum_nat_add N
  linarith

theorem rescaledAllocatedChartTail_nonneg {q : ℕ}
    (data : CountableFiniteNormalTubeData (G := G) q) {epsilon : ℝ}
    (hepsilon : 0 < epsilon) (N : ℕ) :
    0 ≤ rescaledAllocatedChartTail data epsilon N := by
  unfold rescaledAllocatedChartTail
  exact tsum_nonneg fun i => rescaledAllocatedChartMass_nonneg data hepsilon (i + N)

/-- The actual allocated tail is controlled by the matching tail of the
displayed scale-free geometric budget. -/
theorem rescaledAllocatedChartTail_le_scaleFreeChartBudgetTail
    {q : ℕ} (data : CountableFiniteNormalTubeData (G := G) q)
    (hbudget : Summable (scaleFreeChartBudget data))
    (epsilon : ℝ) (hepsilon : 0 < epsilon) (N : ℕ) :
    rescaledAllocatedChartTail data epsilon N ≤ scaleFreeChartBudgetTail data N := by
  unfold rescaledAllocatedChartTail scaleFreeChartBudgetTail
  have hallocated := summable_rescaledAllocatedChartMass_of_summable_scaleFreeChartBudget
    data hbudget epsilon hepsilon
  have hallocated_tail : Summable (fun i : ℕ =>
      rescaledAllocatedChartMass data epsilon (i + N)) := by
    simpa [Function.comp_def] using hallocated.comp_injective
      (show Function.Injective (fun i : ℕ => i + N) from fun i j hij => Nat.add_right_cancel hij)
  have hbudget_tail : Summable (fun i : ℕ => scaleFreeChartBudget data (i + N)) := by
    simpa [Function.comp_def] using hbudget.comp_injective
      (show Function.Injective (fun i : ℕ => i + N) from fun i j hij => Nat.add_right_cancel hij)
  exact hallocated_tail.tsum_le_tsum
    (fun i =>
      (rescaledAllocatedChartMass_le_rescaledChartMass data hepsilon (i + N)).trans
        (rescaledChartMass_le_scaleFreeChartBudget data epsilon (i + N) hepsilon))
    hbudget_tail

theorem scaleFreeChartBudgetTail_tendsto_zero {q : ℕ}
    (data : CountableFiniteNormalTubeData (G := G) q)
    (hbudget : Summable (scaleFreeChartBudget data)) :
    Tendsto (scaleFreeChartBudgetTail data) atTop (𝓝 0) := by
  exact tendsto_tsum_nat_add_of_summable (scaleFreeChartBudget data) hbudget

/-- Fixed-rank, countable-atlas specialization of the two-scale numerator
theorem.  The tail condition is discharged by real common-density allocated
chart masses and the derived geometric budget; finite-head convergence,
literal complement decay, and exact reassembly cannot be skipped. -/
theorem twoScaleNumerator_tendsto_of_finiteNormalAllocatedTail
    {q : ℕ} (data : CountableFiniteNormalTubeData (G := G) q)
    (hbudget : Summable (scaleFreeChartBudget data))
    (full : ℝ → ℝ) (fixedHead complement : ℝ → ℕ → ℝ)
    (headLimit : ℕ → ℝ) (fullLimit : ℝ)
    (hhead : ∀ N : ℕ, Tendsto (fun epsilon : ℝ => fixedHead epsilon N)
      (𝓝[>] (0 : ℝ)) (𝓝 (headLimit N)))
    (hheadLimit : Tendsto headLimit atTop (𝓝 fullLimit))
    (hcomplement : ∀ eta : ℝ, 0 < eta → ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      ∀ N : ℕ, |complement epsilon N| < eta)
    (hreassemble : TwoScaleReassembly full fixedHead
      (rescaledAllocatedChartTail data) complement) :
    Tendsto full (𝓝[>] (0 : ℝ)) (𝓝 fullLimit) := by
  apply twoScaleNumerator_tendsto full fixedHead (rescaledAllocatedChartTail data)
    complement headLimit (scaleFreeChartBudgetTail data) fullLimit hhead hheadLimit
  · filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon N
    exact rescaledAllocatedChartTail_nonneg data hepsilon N
  · filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon N
    exact rescaledAllocatedChartTail_le_scaleFreeChartBudgetTail
      data hbudget epsilon hepsilon N
  · exact scaleFreeChartBudgetTail_tendsto_zero data hbudget
  · exact hcomplement
  · exact hreassemble

/-- The factorwise geometry regime discharges the finite-normal adaptive-tail
summability premise of the preceding theorem.  It still does not manufacture
the finite-head limits, a true complement estimate, or a posterior
reassembly identity. -/
theorem twoScaleNumerator_tendsto_of_uniformFiniteNormalGeometry
    {q : ℕ} (data : CountableFiniteNormalTubeData (G := G) q)
    (regime : UniformFiniteNormalGeometryRegime data)
    (full : ℝ → ℝ) (fixedHead complement : ℝ → ℕ → ℝ)
    (headLimit : ℕ → ℝ) (fullLimit : ℝ)
    (hhead : ∀ N : ℕ, Tendsto (fun epsilon : ℝ => fixedHead epsilon N)
      (𝓝[>] (0 : ℝ)) (𝓝 (headLimit N)))
    (hheadLimit : Tendsto headLimit atTop (𝓝 fullLimit))
    (hcomplement : ∀ eta : ℝ, 0 < eta → ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      ∀ N : ℕ, |complement epsilon N| < eta)
    (hreassemble : TwoScaleReassembly full fixedHead
      (rescaledAllocatedChartTail data) complement) :
    Tendsto full (𝓝[>] (0 : ℝ)) (𝓝 fullLimit) := by
  exact twoScaleNumerator_tendsto_of_finiteNormalAllocatedTail data
    (summable_scaleFreeChartBudget_of_uniformFiniteNormalGeometryRegime data regime)
    full fixedHead complement headLimit fullLimit hhead hheadLimit hcomplement hreassemble

end

end VPSP.P1FiniteNormalTwoScaleAssembly

#print axioms VPSP.P1FiniteNormalTwoScaleAssembly.rescaledAllocatedChartTail_le_scaleFreeChartBudgetTail
#print axioms VPSP.P1FiniteNormalTwoScaleAssembly.scaleFreeChartBudgetTail_tendsto_zero
#print axioms VPSP.P1FiniteNormalTwoScaleAssembly.twoScaleNumerator_tendsto_of_finiteNormalAllocatedTail
#print axioms VPSP.P1FiniteNormalTwoScaleAssembly.twoScaleNumerator_tendsto_of_uniformFiniteNormalGeometry
