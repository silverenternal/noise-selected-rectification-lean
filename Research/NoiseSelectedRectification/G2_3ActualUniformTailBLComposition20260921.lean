import Research.NoiseSelectedRectification.P2G2_3ObservableMassTailBridge20260918

/-!
# G2-3 composition from a uniform actual-tail bound

A uniform actual tail bound indexed by finite heads can be diagonalized along
positive noise.  Once the corresponding finite-head observable decomposition
is supplied, the existing conditional bounded-Lipschitz reassembly applies.
The theorem does not infer that a physical tail controls posterior observables.
-/

namespace VPSP.G2_3ActualUniformTailBLComposition20260921

open Filter MeasureTheory Topology
open VPSP.P1StratifiedTaggedPosteriorLaw
open VPSP.P2G2_3ObservableMassTailBridge

noncomputable section

/-- Select a finite head that makes a uniformly small actual tail smaller than
its positive noise parameter. -/
noncomputable def uniformTailCutoff
    (tailMass : ℕ → ℝ → ℝ)
    (huniform : ∀ eta : ℝ, 0 < eta → ∃ N : ℕ, ∀ epsilon : ℝ,
      tailMass N epsilon < eta) : ℝ → ℕ :=
  fun epsilon => if hpos : 0 < epsilon then
    Classical.choose (huniform epsilon hpos)
  else 0

/-- The diagonal head selection converts a nonnegative uniform actual-tail
bound into a vanishing scalar tail along positive noise. -/
theorem tendsto_uniformTailCutoff_mass_zero
    (tailMass : ℕ → ℝ → ℝ)
    (hnonneg : ∀ N epsilon, 0 ≤ tailMass N epsilon)
    (huniform : ∀ eta : ℝ, 0 < eta → ∃ N : ℕ, ∀ epsilon : ℝ,
      tailMass N epsilon < eta) :
    Tendsto (fun epsilon : ℝ => tailMass (uniformTailCutoff tailMass huniform epsilon) epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  apply squeeze_zero' (g := fun epsilon : ℝ => epsilon)
  · filter_upwards with epsilon
    exact hnonneg _ _
  · filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    change 0 < epsilon at hepsilon
    rw [uniformTailCutoff, dif_pos hepsilon]
    exact le_of_lt (Classical.choose_spec (huniform epsilon hepsilon) epsilon)
  · exact tendsto_id.mono_left nhdsWithin_le_nhds

/-- A uniform actual-tail family, diagonalized by `uniformTailCutoff`, supplies
exactly the scalar vanishing-tail input for conditional finite-head BL
reassembly.  The finite-head identities and the observable domination remain
explicit because an actual physical integral is not automatically a posterior
observable bound. -/
theorem boundedLipschitzConverges_of_uniform_actualTail_and_observable_bridge
    {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
    {ι : Type*} [Fintype ι]
    (law head : ℝ → Measure X) (components : ι → ℝ → Measure X)
    (limitLaw : Measure X) (componentLimits : ι → Measure X)
    (weight : ι → ℝ) (tailMass : ℕ → ℝ → ℝ)
    (hnonneg : ∀ N epsilon, 0 ≤ tailMass N epsilon)
    (huniform : ∀ eta : ℝ, 0 < eta → ∃ N : ℕ, ∀ epsilon : ℝ,
      tailMass N epsilon < eta)
    (hcomponent : ∀ i, BoundedLipschitzConverges (components i) (componentLimits i))
    (hhead : ∀ test : X → ℝ, IsUnitBoundedLipschitz test →
      ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
        (∫ x, test x ∂head epsilon) =
          ∑ i, weight i * (∫ x, test x ∂components i epsilon))
    (hlimit : ∀ test : X → ℝ, IsUnitBoundedLipschitz test →
        (∫ x, test x ∂limitLaw) =
          ∑ i, weight i * (∫ x, test x ∂componentLimits i))
    (hobservable_actualTail : ∀ test : X → ℝ, IsUnitBoundedLipschitz test →
      ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
        |(∫ x, test x ∂law epsilon) - (∫ x, test x ∂head epsilon)| ≤
          tailMass (uniformTailCutoff tailMass huniform epsilon) epsilon) :
    BoundedLipschitzConverges law limitLaw := by
  apply boundedLipschitzConverges_of_finset_head_and_vanishing_mass_tail
    law head components limitLaw componentLimits weight
    (fun epsilon => tailMass (uniformTailCutoff tailMass huniform epsilon) epsilon)
    hcomponent hhead hlimit
  · exact tendsto_uniformTailCutoff_mass_zero tailMass hnonneg huniform
  · filter_upwards with epsilon
    exact hnonneg _ _
  · exact hobservable_actualTail

end
end VPSP.G2_3ActualUniformTailBLComposition20260921

#print axioms VPSP.G2_3ActualUniformTailBLComposition20260921.tendsto_uniformTailCutoff_mass_zero
#print axioms VPSP.G2_3ActualUniformTailBLComposition20260921.boundedLipschitzConverges_of_uniform_actualTail_and_observable_bridge
