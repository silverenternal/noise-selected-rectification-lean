import Research.NoiseSelectedRectification.G2_3MinimalFiniteTailObservableInterface20260919
import Research.NoiseSelectedRectification.P2G2_3ObservableMassTailBridge20260918

/-!
# Minimal conditional BL reassembly for G2-3

This shortened composition uses the minimal fixed-test observable interface:
finite tail mass plus law/head decomposition and integrability.  It removes
the redundant tail-side integrability arguments from the full BL theorem.
-/

namespace VPSP.G2_3MinimalConditionalBLReassembly20260919

open Filter MeasureTheory Topology
open VPSP.P1StratifiedTaggedPosteriorLaw
open VPSP.P2G2_3ObservableMassTailBridge
open VPSP.G2_3MinimalFiniteTailObservableInterface20260919

noncomputable section

theorem boundedLipschitzConverges_of_minimal_finite_tail_contract
    {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
    {ι : Type*} [Fintype ι]
    (law head tail : ℝ → Measure X)
    (components : ι → ℝ → Measure X)
    (limitLaw : Measure X) (componentLimits : ι → Measure X)
    (weight : ι → ℝ)
    (hcomponent : ∀ i, BoundedLipschitzConverges (components i) (componentLimits i))
    (hhead : ∀ test : X → ℝ, IsUnitBoundedLipschitz test →
      ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
        (∫ x, test x ∂head epsilon) =
          ∑ i, weight i * (∫ x, test x ∂components i epsilon))
    (hlimit : ∀ test : X → ℝ, IsUnitBoundedLipschitz test →
        (∫ x, test x ∂limitLaw) =
          ∑ i, weight i * (∫ x, test x ∂componentLimits i))
    (hdecomp : ∀ test : X → ℝ, IsUnitBoundedLipschitz test →
      ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
        law epsilon = head epsilon + tail epsilon)
    (hfinite : ∀ test : X → ℝ, IsUnitBoundedLipschitz test →
      ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), tail epsilon Set.univ < ⊤)
    (hlaw_integrable : ∀ test : X → ℝ, IsUnitBoundedLipschitz test →
      ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), Integrable test (law epsilon))
    (hhead_integrable : ∀ test : X → ℝ, IsUnitBoundedLipschitz test →
      ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), Integrable test (head epsilon))
    (htailMass_zero : Tendsto (fun epsilon : ℝ => (tail epsilon).real Set.univ)
      (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    BoundedLipschitzConverges law limitLaw := by
  apply boundedLipschitzConverges_of_finset_head_and_vanishing_mass_tail
    law head components limitLaw componentLimits weight
    (fun epsilon : ℝ => (tail epsilon).real Set.univ)
    hcomponent hhead hlimit htailMass_zero
    (Filter.Eventually.of_forall (fun _ => ENNReal.toReal_nonneg))
    (fun test htest => eventually_observable_mass_bound_of_finite_tail_measure_decomposition
      law head tail test htest (hdecomp test htest) (hfinite test htest)
      (hlaw_integrable test htest) (hhead_integrable test htest))

end
end VPSP.G2_3MinimalConditionalBLReassembly20260919

#print axioms VPSP.G2_3MinimalConditionalBLReassembly20260919.boundedLipschitzConverges_of_minimal_finite_tail_contract
