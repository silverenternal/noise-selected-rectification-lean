import Research.NoiseSelectedRectification.G2_3ObservableMassFromTailMeasure20260919
import Research.NoiseSelectedRectification.P2G2_3ObservableMassTailBridge20260918

/-!
# G2-3 full BL convergence from an explicit tail-measure decomposition

This is the conditional composition endpoint: finite-head component limits,
an eventual `law = head + tailMeasure` decomposition, and vanishing total
tail mass imply full bounded-Lipschitz convergence.  The tail-measure
decomposition is not inferred from NSR-S geometry.
-/

namespace VPSP.G2_3ConditionalBLFromTailMeasure20260919

open Filter MeasureTheory Topology
open VPSP.P1StratifiedTaggedPosteriorLaw
open VPSP.P2G2_3ObservableMassTailBridge
open VPSP.G2_3ObservableMassFromTailMeasure20260919

noncomputable section

theorem boundedLipschitzConverges_of_tailMeasure_decomposition
    {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
    {ι : Type*} [Fintype ι]
    (law head : ℝ → Measure X) (tail : ℝ → Measure X)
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
    (hlaw_integrable : ∀ test : X → ℝ, IsUnitBoundedLipschitz test →
      ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), Integrable test (law epsilon))
    (hhead_integrable : ∀ test : X → ℝ, IsUnitBoundedLipschitz test →
      ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), Integrable test (head epsilon))
    (htail_integrable : ∀ test : X → ℝ, IsUnitBoundedLipschitz test →
      ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), Integrable test (tail epsilon))
    (htail_norm_integrable : ∀ test : X → ℝ, IsUnitBoundedLipschitz test →
      ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
        Integrable (fun x => ‖test x‖) (tail epsilon))
    (htail_one_integrable : ∀ test : X → ℝ, IsUnitBoundedLipschitz test →
      ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
        Integrable (fun _ : X => (1 : ℝ)) (tail epsilon))
    (htailMass_zero : Tendsto (fun epsilon : ℝ => (tail epsilon).real Set.univ)
      (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    BoundedLipschitzConverges law limitLaw := by
  apply boundedLipschitzConverges_of_finset_head_and_vanishing_mass_tail
    law head components limitLaw componentLimits weight
    (fun epsilon : ℝ => (tail epsilon).real Set.univ)
    hcomponent hhead hlimit
    htailMass_zero
    (Filter.Eventually.of_forall (fun _ => ENNReal.toReal_nonneg))
    (fun test' htest' =>
      eventually_observable_mass_bound_of_tailMeasure_decomposition
        law head tail test' htest' (hdecomp test' htest')
        (hlaw_integrable test' htest') (hhead_integrable test' htest')
        (htail_integrable test' htest') (htail_norm_integrable test' htest')
        (htail_one_integrable test' htest'))

end
end VPSP.G2_3ConditionalBLFromTailMeasure20260919

#print axioms VPSP.G2_3ConditionalBLFromTailMeasure20260919.boundedLipschitzConverges_of_tailMeasure_decomposition
