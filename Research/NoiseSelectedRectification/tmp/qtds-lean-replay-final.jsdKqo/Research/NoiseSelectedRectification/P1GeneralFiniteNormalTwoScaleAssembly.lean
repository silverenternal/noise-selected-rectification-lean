import Research.NoiseSelectedRectification.P1GeneralFiniteNormalIntrinsicBudget
import Research.NoiseSelectedRectification.P1TwoScalePosteriorAssembly

/-!
# Two-scale assembly for arbitrary finite tangent-by-normal atlases

The adaptive tail is supplied by literal allocated masses of one global
likelihood in arbitrary finite local coordinates.  The only remaining
analytic inputs are finite-head limits, complement decay, and exact posterior
reassembly; the theorem does not hide them in its geometry condition.
-/

namespace VPSP.P1GeneralFiniteNormalTwoScaleAssembly

open Filter Topology
open VPSP.P1CountableGeneralFiniteNormalTubeMass
open VPSP.P1GeneralFiniteNormalIntrinsicBudget
open VPSP.P1TwoScalePosteriorAssembly

noncomputable section

variable {G : Type*} [NormedAddCommGroup G]

def rescaledAllocatedChartTail {p q : ℕ}
    (data : CountableGeneralFiniteNormalTubeData (G := G) p q)
    (epsilon : ℝ) (N : ℕ) : ℝ :=
  ∑' i : ℕ, rescaledAllocatedChartMass data epsilon (i + N)

def scaleFreeChartBudgetTail {p q : ℕ}
    (data : CountableGeneralFiniteNormalTubeData (G := G) p q) (N : ℕ) : ℝ :=
  ∑' i : ℕ, scaleFreeChartBudget data (i + N)

private theorem tendsto_tsum_nat_add_of_summable (f : ℕ → ℝ) (hf : Summable f) :
    Tendsto (fun N : ℕ => ∑' i : ℕ, f (i + N)) atTop (𝓝 0) := by
  have hpartial : Tendsto (fun N : ℕ => ∑ i ∈ Finset.range N, f i)
      atTop (𝓝 (∑' i : ℕ, f i)) := hf.hasSum.tendsto_sum_nat
  have hconstant : Tendsto (fun _ : ℕ => ∑' i : ℕ, f i)
      atTop (𝓝 (∑' i : ℕ, f i)) := tendsto_const_nhds
  have hdifference : Tendsto (fun N : ℕ =>
      (∑' i : ℕ, f i) - ∑ i ∈ Finset.range N, f i) atTop (𝓝 0) := by
    simpa using hconstant.sub hpartial
  apply hdifference.congr'
  filter_upwards with N
  have hsplit := hf.sum_add_tsum_nat_add N
  linarith

theorem rescaledAllocatedChartTail_nonneg {p q : ℕ}
    (data : CountableGeneralFiniteNormalTubeData (G := G) p q) {epsilon : ℝ}
    (hepsilon : 0 < epsilon) (N : ℕ) :
    0 ≤ rescaledAllocatedChartTail data epsilon N := by
  unfold rescaledAllocatedChartTail
  exact tsum_nonneg fun i => rescaledAllocatedChartMass_nonneg data hepsilon (i + N)

theorem rescaledAllocatedChartTail_le_scaleFreeChartBudgetTail {p q : ℕ}
    (data : CountableGeneralFiniteNormalTubeData (G := G) p q)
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

theorem scaleFreeChartBudgetTail_tendsto_zero {p q : ℕ}
    (data : CountableGeneralFiniteNormalTubeData (G := G) p q)
    (hbudget : Summable (scaleFreeChartBudget data)) :
    Tendsto (scaleFreeChartBudgetTail data) atTop (𝓝 0) :=
  tendsto_tsum_nat_add_of_summable (scaleFreeChartBudget data) hbudget

theorem twoScaleNumerator_tendsto_of_generalFiniteNormalAllocatedTail
    {p q : ℕ} (data : CountableGeneralFiniteNormalTubeData (G := G) p q)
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
    exact rescaledAllocatedChartTail_le_scaleFreeChartBudgetTail data hbudget epsilon hepsilon N
  · exact scaleFreeChartBudgetTail_tendsto_zero data hbudget
  · exact hcomplement
  · exact hreassemble

theorem twoScaleNumerator_tendsto_of_uniformGeneralFiniteNormalGeometry
    {p q : ℕ} (data : CountableGeneralFiniteNormalTubeData (G := G) p q)
    (regime : UniformGeneralFiniteNormalGeometryRegime data)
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
  exact twoScaleNumerator_tendsto_of_generalFiniteNormalAllocatedTail data
    (summable_scaleFreeChartBudget_of_uniformGeneralFiniteNormalGeometryRegime data regime)
    full fixedHead complement headLimit fullLimit hhead hheadLimit hcomplement hreassemble

/-- The nonuniform spectral regime discharges the same tail condition while
retaining the product of the chart-specific normal scales. -/
theorem twoScaleNumerator_tendsto_of_spectralGeneralFiniteNormalGeometry
    {p q : ℕ} (data : CountableGeneralFiniteNormalTubeData (G := G) p q)
    (regime : SpectralGeneralFiniteNormalGeometryRegime data)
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
  exact twoScaleNumerator_tendsto_of_generalFiniteNormalAllocatedTail data
    (summable_scaleFreeChartBudget_of_spectralGeneralFiniteNormalGeometryRegime data regime)
    full fixedHead complement headLimit fullLimit hhead hheadLimit hcomplement hreassemble

end

end VPSP.P1GeneralFiniteNormalTwoScaleAssembly

#print axioms VPSP.P1GeneralFiniteNormalTwoScaleAssembly.rescaledAllocatedChartTail_le_scaleFreeChartBudgetTail
#print axioms VPSP.P1GeneralFiniteNormalTwoScaleAssembly.twoScaleNumerator_tendsto_of_generalFiniteNormalAllocatedTail
#print axioms VPSP.P1GeneralFiniteNormalTwoScaleAssembly.twoScaleNumerator_tendsto_of_uniformGeneralFiniteNormalGeometry
#print axioms VPSP.P1GeneralFiniteNormalTwoScaleAssembly.twoScaleNumerator_tendsto_of_spectralGeneralFiniteNormalGeometry
