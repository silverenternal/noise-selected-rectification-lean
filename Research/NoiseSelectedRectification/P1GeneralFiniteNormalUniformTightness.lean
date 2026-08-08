import Research.NoiseSelectedRectification.P1GeneralFiniteNormalTwoScaleAssembly

/-!
# Uniform rescaled tail control from intrinsic finite-normal geometry

The local countable-atlas bridge already bounds every positive-noise allocated
chart mass by a scale-free geometric budget.  This module upgrades the
intrinsic uniform and spectral regimes to a *uniform-in-noise tail theorem*.
No caller may supply a `Summable` budget: summability is derived internally
from the displayed geometric decay and normal-scale hypotheses.

This controls the countable atlas tail only.  It cannot control the literal
near-level complement, because the current chart data contain neither a
global residual on the ambient space nor a theorem that its low-energy
sublevel set is covered by the chart images.
-/

namespace VPSP.P1GeneralFiniteNormalUniformTightness

open Filter Topology
open VPSP.P1CountableGeneralFiniteNormalTubeMass
open VPSP.P1GeneralFiniteNormalIntrinsicBudget
open VPSP.P1GeneralFiniteNormalTwoScaleAssembly

noncomputable section

variable {G : Type*} [NormedAddCommGroup G]

/-- The geometric countable atlas has a rescaled tail which is uniformly
small over all positive noise levels after a sufficiently large finite head.
This is the discrete uniform-integrability/tightness statement needed by the
`N`-then-`epsilon` assembly, stated directly for the actual allocated masses.
-/
def UniformRescaledAllocatedAtlasTail {p q : ℕ}
    (data : CountableGeneralFiniteNormalTubeData (G := G) p q) : Prop :=
  ∀ eta : ℝ, 0 < eta → ∃ N : ℕ, ∀ M : ℕ, N ≤ M → ∀ epsilon : ℝ,
    0 < epsilon → rescaledAllocatedChartTail data epsilon M < eta

private theorem uniformRescaledAllocatedAtlasTail_of_derivedBudget
    {p q : ℕ} (data : CountableGeneralFiniteNormalTubeData (G := G) p q)
    (hbudget : Summable (scaleFreeChartBudget data)) :
    UniformRescaledAllocatedAtlasTail data := by
  intro eta heta
  have hlimit : Tendsto (scaleFreeChartBudgetTail data) atTop (𝓝 0) :=
    scaleFreeChartBudgetTail_tendsto_zero data hbudget
  have hevent : ∀ᶠ M : ℕ in atTop, scaleFreeChartBudgetTail data M < eta :=
    (tendsto_order.1 hlimit).2 eta heta
  obtain ⟨N, hN⟩ := hevent.exists_forall_of_atTop
  refine ⟨N, ?_⟩
  intro M hNM epsilon hepsilon
  exact lt_of_le_of_lt
    (rescaledAllocatedChartTail_le_scaleFreeChartBudgetTail data hbudget epsilon hepsilon M)
    (hN M hNM)

/-- Uniform factorwise tube geometry gives a genuine uniform-in-positive-noise
rescaled tail estimate.  Its proof uses the regime's Gaussian-weighted
tangential decay and normal-scale floors; no chart-envelope or summability
assumption occurs in this public theorem. -/
theorem uniformRescaledAllocatedAtlasTail_of_uniformGeneralFiniteNormalGeometryRegime
    {p q : ℕ} (data : CountableGeneralFiniteNormalTubeData (G := G) p q)
    (regime : UniformGeneralFiniteNormalGeometryRegime data) :
    UniformRescaledAllocatedAtlasTail data :=
  uniformRescaledAllocatedAtlasTail_of_derivedBudget data
    (summable_scaleFreeChartBudget_of_uniformGeneralFiniteNormalGeometryRegime data regime)

/-- The same uniform tail control follows from the nonuniform spectral
regime.  This preserves the chartwise product of normal scales and is the
correct finite-dimensional precursor of a `pi / sqrt(det(A* A))` geometry
condition, rather than a minimum-scale surrogate. -/
theorem uniformRescaledAllocatedAtlasTail_of_spectralGeneralFiniteNormalGeometryRegime
    {p q : ℕ} (data : CountableGeneralFiniteNormalTubeData (G := G) p q)
    (regime : SpectralGeneralFiniteNormalGeometryRegime data) :
    UniformRescaledAllocatedAtlasTail data :=
  uniformRescaledAllocatedAtlasTail_of_derivedBudget data
    (summable_scaleFreeChartBudget_of_spectralGeneralFiniteNormalGeometryRegime data regime)

end

end VPSP.P1GeneralFiniteNormalUniformTightness

#print axioms
  VPSP.P1GeneralFiniteNormalUniformTightness.uniformRescaledAllocatedAtlasTail_of_uniformGeneralFiniteNormalGeometryRegime
#print axioms
  VPSP.P1GeneralFiniteNormalUniformTightness.uniformRescaledAllocatedAtlasTail_of_spectralGeneralFiniteNormalGeometryRegime
