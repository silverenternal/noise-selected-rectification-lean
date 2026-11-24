import Research.NoiseSelectedRectification.P2PosteriorProbabilityWrapper
import Research.NoiseSelectedRectification.P2PosteriorReassemblyComposition

namespace VPSP.P3FiniteNoiseObservableLimit

open Filter Topology MeasureTheory
open VPSP.P1StratifiedTaggedPosteriorLaw
open VPSP.P2PosteriorProbabilityWrapper
open VPSP.P2PosteriorReassemblyComposition

noncomputable section

variable {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]

/-- Conditional finite-noise observable limit: eventual equality for every
unit-BL observable transfers a witness BL limit to the packaged literal law.
All normalization and geometric hypotheses remain explicit inputs. -/
theorem tendsto_package_of_eventual_observable_reassembly
    (raw witness : ℝ → Measure X)
    (hprob : ∀ epsilon : ℝ, IsProbabilityMeasure (raw epsilon))
    (limitLaw : ProbabilityMeasure X)
    (hwitness : BoundedLipschitzConverges witness (limitLaw : Measure X))
    (hreassembly : ∀ test : X → ℝ, IsUnitBoundedLipschitz test →
      ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
        (∫ x, test x ∂raw epsilon) = ∫ x, test x ∂witness epsilon) :
    Tendsto (package raw hprob) (𝓝[>] (0 : ℝ)) (𝓝 limitLaw) := by
  apply tendsto_package_of_boundedLipschitzConverges raw hprob limitLaw
  exact boundedLipschitzConverges_of_eventual_observable_reassembly
    raw witness limitLaw hwitness hreassembly

end
end VPSP.P3FiniteNoiseObservableLimit

#print axioms VPSP.P3FiniteNoiseObservableLimit.tendsto_package_of_eventual_observable_reassembly
