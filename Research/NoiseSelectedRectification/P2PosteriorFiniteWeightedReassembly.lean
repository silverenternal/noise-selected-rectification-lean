import Research.NoiseSelectedRectification.P2PosteriorReassemblyComposition

/-!
# Finite weighted posterior reassembly

This is a purely analytic finite-head bridge.  Component posterior laws may be
reassembled into an aggregate law when every unit-BL observable has the same
(eventual) finite weighted sum, and the candidate limit law has the matching
weighted sum.  The theorem deliberately carries these identities as premises:
it does not manufacture an allocated-to-image witness or a physical charge
bound for NSR-S.
-/

namespace VPSP.P2PosteriorFiniteWeightedReassembly

open Filter Topology MeasureTheory
open VPSP.P1StratifiedTaggedPosteriorLaw
open scoped BigOperators

noncomputable section

/-- A finite weighted family of component BL limits reassembles to an aggregate
BL limit once the aggregate and limiting integrals agree with the same weighted
sum.  The equalities are observable-wise, so no unproved measure decomposition
is hidden in this interface. -/
theorem boundedLipschitzConverges_of_finset_weighted_reassembly
    {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
    {ι : Type*} [Fintype ι]
    (aggregate : ℝ → Measure X) (components : ι → ℝ → Measure X)
    (limitLaw : Measure X) (componentLimits : ι → Measure X)
    (weight : ι → ℝ)
    (hcomponent : ∀ i, BoundedLipschitzConverges (components i) (componentLimits i))
    (haggregate : ∀ test : X → ℝ, IsUnitBoundedLipschitz test →
      ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
        (∫ x, test x ∂aggregate epsilon) =
          ∑ i, weight i * (∫ x, test x ∂components i epsilon))
    (hlimit : ∀ test : X → ℝ, IsUnitBoundedLipschitz test →
        (∫ x, test x ∂limitLaw) =
          ∑ i, weight i * (∫ x, test x ∂componentLimits i)) :
    BoundedLipschitzConverges aggregate limitLaw := by
  intro test htest
  have hcomponent_tendsto : ∀ i : ι,
      Tendsto (fun epsilon : ℝ =>
        weight i * (∫ x, test x ∂components i epsilon))
        (𝓝[>] (0 : ℝ))
        (𝓝 (weight i * (∫ x, test x ∂componentLimits i))) := by
    intro i
    exact (hcomponent i test htest).const_mul (weight i)
  have hsum : Tendsto (fun epsilon : ℝ =>
      ∑ i, weight i * (∫ x, test x ∂components i epsilon))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∑ i, weight i * (∫ x, test x ∂componentLimits i))) := by
    simpa only [Finset.sum_apply] using
      (tendsto_finsetSum (s := (Finset.univ : Finset ι))
        (fun i _ => hcomponent_tendsto i))
  have hsum_aggregate : Tendsto (fun epsilon : ℝ =>
      (∫ x, test x ∂aggregate epsilon))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∑ i, weight i * (∫ x, test x ∂componentLimits i))) := by
    apply hsum.congr'
    filter_upwards [haggregate test htest] with epsilon heq
    exact heq.symm
  rw [hlimit test htest]
  exact hsum_aggregate

end
end VPSP.P2PosteriorFiniteWeightedReassembly

#print axioms VPSP.P2PosteriorFiniteWeightedReassembly.boundedLipschitzConverges_of_finset_weighted_reassembly
