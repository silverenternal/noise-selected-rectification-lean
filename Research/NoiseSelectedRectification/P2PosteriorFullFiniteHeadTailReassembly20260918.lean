import Research.NoiseSelectedRectification.P2PosteriorFiniteWeightedReassembly
import Research.NoiseSelectedRectification.P2NSRSAsymptoticPhysicalReassembly
import Research.NoiseSelectedRectification.P2G2NormalizedPosteriorTailFromEnvelope20260918
import Research.NoiseSelectedRectification.P2NSRSNormalizedPosteriorTailTransport

/-!
# Conditional full posterior reassembly from a finite head and a vanishing tail

This file composes two independent analytic contracts.  A finite family of
component posterior laws gives a bounded--Lipschitz limit for a head witness;
an observable tail bound then transfers that limit to the literal aggregate
posterior.  The hypotheses deliberately expose both contracts, so this atom
does not claim that an NSR-S allocation supplies either one.
-/

namespace VPSP.P2PosteriorFullFiniteHeadTailReassembly

open Filter Topology MeasureTheory
open VPSP.P1StratifiedTaggedPosteriorLaw
open VPSP.P2PosteriorFiniteWeightedReassembly
open VPSP.P2NSRSAsymptoticPhysicalReassembly

noncomputable section

/-- A finite weighted head with a vanishing observable tail yields the full
posterior bounded--Lipschitz limit.  The head identities and tail estimate are
observable-wise premises; no geometric image or allocation statement is
hidden in this composition theorem. -/
theorem boundedLipschitzConverges_of_finset_head_and_vanishing_tail
    {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
    {ι : Type*} [Fintype ι]
    (law head : ℝ → Measure X) (components : ι → ℝ → Measure X)
    (limitLaw : Measure X) (componentLimits : ι → Measure X)
    (weight : ι → ℝ) (tail : ℝ → ℝ)
    (hcomponent : ∀ i, BoundedLipschitzConverges (components i) (componentLimits i))
    (hhead : ∀ test : X → ℝ, IsUnitBoundedLipschitz test →
      ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
        (∫ x, test x ∂head epsilon) =
          ∑ i, weight i * (∫ x, test x ∂components i epsilon))
    (hlimit : ∀ test : X → ℝ, IsUnitBoundedLipschitz test →
        (∫ x, test x ∂limitLaw) =
          ∑ i, weight i * (∫ x, test x ∂componentLimits i))
    (htail_zero : Tendsto tail (𝓝[>] (0 : ℝ)) (𝓝 0))
    (htail_bound : ∀ test : X → ℝ, IsUnitBoundedLipschitz test →
      ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
        |(∫ x, test x ∂law epsilon) - (∫ x, test x ∂head epsilon)| <= tail epsilon) :
    BoundedLipschitzConverges law limitLaw := by
  have hhead_limit : BoundedLipschitzConverges head limitLaw :=
    boundedLipschitzConverges_of_finset_weighted_reassembly
      head components limitLaw componentLimits weight hcomponent hhead hlimit
  exact boundedLipschitzConverges_of_eventual_observable_tail_bound
    law head limitLaw hhead_limit tail htail_zero htail_bound

end
end VPSP.P2PosteriorFullFiniteHeadTailReassembly

#print axioms VPSP.P2PosteriorFullFiniteHeadTailReassembly.boundedLipschitzConverges_of_finset_head_and_vanishing_tail
