import Research.NoiseSelectedRectification.P2BoundedLipschitzWeakTopology

/-! A minimal wrapper turning a literal family of normalized posterior measures
into `ProbabilityMeasure`s.  The probability hypothesis is explicit for every
noise value; this file supplies no normalization or geometric argument. -/

namespace VPSP.P2PosteriorProbabilityWrapper

open Filter Topology MeasureTheory
open VPSP.P1StratifiedTaggedPosteriorLaw
open VPSP.P2BoundedLipschitzWeakTopology

noncomputable section

variable {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]

/-- Package an already normalized literal posterior family as probability
measures.  `hprob` is the required full-mass certificate at every epsilon. -/
def package (raw : ℝ → Measure X)
    (hprob : ∀ epsilon : ℝ, IsProbabilityMeasure (raw epsilon)) :
    ℝ → ProbabilityMeasure X :=
  fun epsilon => ⟨raw epsilon, hprob epsilon⟩

@[simp] theorem coe_package (raw : ℝ → Measure X)
    (hprob : ∀ epsilon : ℝ, IsProbabilityMeasure (raw epsilon))
    (epsilon : ℝ) : (package raw hprob epsilon : Measure X) = raw epsilon := rfl

/-- A literal posterior family with full-mass certificates inherits the
probability-measure weak limit from its BL convergence.  This is conditional
on the supplied BL limit and normalization certificates. -/
theorem tendsto_package_of_boundedLipschitzConverges
    (raw : ℝ → Measure X) (hprob : ∀ epsilon : ℝ,
      IsProbabilityMeasure (raw epsilon)) (limitLaw : ProbabilityMeasure X)
    (hBL : BoundedLipschitzConverges raw (limitLaw : Measure X)) :
    Tendsto (package raw hprob) (𝓝[>] (0 : ℝ)) (𝓝 limitLaw) := by
  apply probabilityMeasure_tendsto_of_boundedLipschitzConverges
  simpa only [coe_package] using hBL

end
end VPSP.P2PosteriorProbabilityWrapper

#print axioms VPSP.P2PosteriorProbabilityWrapper.package
#print axioms VPSP.P2PosteriorProbabilityWrapper.tendsto_package_of_boundedLipschitzConverges
