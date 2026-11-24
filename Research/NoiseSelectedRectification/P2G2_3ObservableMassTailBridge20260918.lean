import Research.NoiseSelectedRectification.P2PosteriorFullFiniteHeadTailReassembly20260918

/-!
# G2-3 observable tail bridge from a posterior mass bound

This atom connects the finite-head/tail BL reassembly interface to a literal
nonnegative tail-mass estimate.  The estimate is deliberately supplied as an
observable-wise domination hypothesis: a geometric physical-tail mass can be
used only after proving that domination for the actual posterior measures.
Thus this file does not infer an allocated-image identity or a physical-tail
bound from the canonical allocation alone.
-/

namespace VPSP.P2G2_3ObservableMassTailBridge

open Filter Topology MeasureTheory
open VPSP.P1StratifiedTaggedPosteriorLaw
open VPSP.P2PosteriorFullFiniteHeadTailReassembly

noncomputable section

/-- A vanishing nonnegative physical-tail mass controls every unit-BL
observable discrepancy between a full posterior law and its finite head, and
therefore upgrades the finite-head limit to the full BL limit.  The
`hobservable_mass` premise is the exact analytic bridge required to instantiate
this theorem with a canonical residual tail. -/
theorem boundedLipschitzConverges_of_finset_head_and_vanishing_mass_tail
    {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
    {ι : Type*} [Fintype ι]
    (law head : ℝ → Measure X) (components : ι → ℝ → Measure X)
    (limitLaw : Measure X) (componentLimits : ι → Measure X)
    (weight : ι → ℝ) (tailMass : ℝ → ℝ)
    (hcomponent : ∀ i, BoundedLipschitzConverges (components i) (componentLimits i))
    (hhead : ∀ test : X → ℝ, IsUnitBoundedLipschitz test →
      ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
        (∫ x, test x ∂head epsilon) =
          ∑ i, weight i * (∫ x, test x ∂components i epsilon))
    (hlimit : ∀ test : X → ℝ, IsUnitBoundedLipschitz test →
        (∫ x, test x ∂limitLaw) =
          ∑ i, weight i * (∫ x, test x ∂componentLimits i))
    (htailMass_zero : Tendsto tailMass (𝓝[>] (0 : ℝ)) (𝓝 0))
    (htailMass_nonneg : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), 0 ≤ tailMass epsilon)
    (hobservable_mass : ∀ test : X → ℝ, IsUnitBoundedLipschitz test →
      ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
        |(∫ x, test x ∂law epsilon) - (∫ x, test x ∂head epsilon)|
          ≤ tailMass epsilon) :
    BoundedLipschitzConverges law limitLaw := by
  exact boundedLipschitzConverges_of_finset_head_and_vanishing_tail
    law head components limitLaw componentLimits weight tailMass hcomponent hhead hlimit
    htailMass_zero hobservable_mass

end
end VPSP.P2G2_3ObservableMassTailBridge

#print axioms VPSP.P2G2_3ObservableMassTailBridge.boundedLipschitzConverges_of_finset_head_and_vanishing_mass_tail
