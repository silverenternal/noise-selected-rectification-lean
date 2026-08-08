import Research.NoiseSelectedRectification.P1PeriodicMixedCodimensionPublicationTheorem
import Research.NoiseSelectedRectification.P1RadialComplexityDichotomy

/-!
# Closed concrete route for nonproper singular Gaussian posteriors

This file is deliberately a **route closure**, rather than a new general
coarea theorem.  It packages three fully explicit nonlinear Gaussian
posteriors which together discharge the positive, sharpness, and
non-vacuity obligations for the narrowed P1 route:

* a periodic map with a noncompact codimension-one sheet and countably many
  codimension-two branches, whose *actual* posterior selects the sheet;
* a radial countable-circle posterior with a literal `pi / J` coefficient,
  derived fixed-atlas complexity, and an ambient posterior-law limit;
* a smooth scalar posterior with escaping mass when every admissible
  fixed-atlas complexity budget diverges.

Nothing here asserts that these examples imply a theorem for arbitrary clean
fibres.  In particular it does not introduce a general normal-bundle,
coarea, allocation-trace, or dynamic-plan theorem by packaging existing
results.  The value of the entry point is that a referee can audit the exact
positive and negative statements from one theorem without mistaking them for
the still-open general P1 programme.
-/

namespace VPSP.P1ConcreteRouteClosure

open Filter MeasureTheory Set Topology

open VPSP.P1PeriodicMixedCodimensionPublicationTheorem
open VPSP.P1RadialComplexityDichotomy

noncomputable section

/-- **Concrete P1 route closure.**  The positive periodic posterior is a
genuine probability-law result on a nonproper mixed-codimension fibre.  The
radial and escaping clauses show, respectively, that the `pi / J` plus
fixed-atlas complexity accounting is realised by another noncompact model,
and that without global complexity control a real normalized posterior can
lose tightness.  Each clause concerns an actual likelihood-normalized
posterior; none is a branch-label surrogate. -/
theorem concrete_nonproper_posterior_route :
    (∀ z : ℝ × ℝ,
      VPSP.P1PeriodicMixedCodimensionWitness.periodicMixedForward z = ((0 : ℝ), (0 : ℝ)) ↔
        z.2 = 0 ∨ ∃ n : ℤ,
          z = VPSP.P1PeriodicMixedCodimensionWitness.periodicIsolatedPoint n) ∧
    (∀ {delta : ℝ}, 0 < delta →
      Tendsto
        (fun epsilon : ℝ =>
          ∫ x in
              (VPSP.P1PeriodicMixedCodimensionSelection.periodicSheetNormalTube delta)ᶜ,
            VPSP.P1PeriodicMixedCodimensionGaussianTail.periodicPosteriorWeight epsilon x ∂volume)
        (𝓝[>] (0 : ℝ)) (𝓝 0)) ∧
      VPSP.P1StratifiedTaggedPosteriorLaw.BoundedLipschitzConverges
      VPSP.P1PeriodicMixedCodimensionFullRescaledLaw.periodicCollapsedRescaledSheetMeasure
      VPSP.P1PeriodicMixedCodimensionRescaledSheet.periodicSheetRescaledLimitMeasure ∧
    VPSP.P1StratifiedTaggedPosteriorLaw.BoundedLipschitzConverges
      VPSP.P1PeriodicMixedCodimensionFullRescaledLaw.periodicPosteriorMeasure
      VPSP.P1PeriodicMixedCodimensionAmbientLaw.periodicAmbientLimitMeasure ∧
    (∀ q : ℕ, Summable
      (VPSP.P1RadialFixedAtlasQuantitativeRemainder.positiveCausticFixedAtlasDisplayedComplexity q)) ∧
    (∀ q : ℕ, ∀ radius remainder overlap : ℕ → ℝ,
      (∀ n, 0 < radius n) →
      (∀ n, 0 ≤ remainder n) →
      (∀ n, 1 ≤ overlap n) →
      ¬ Summable
        (VPSP.P1EscapingTubeComplexity.escapingDisplayedAtlasComplexityTerm
          q radius remainder overlap) ∧
        ∀ (K : Set ℝ), IsCompact K → ∀ ⦃eta : ℝ⦄, 0 < eta →
          ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
            VPSP.P1EscapingPosteriorModel.escapingPosteriorMass
              (VPSP.P1EscapingPosteriorCounterexample.escapingNoise N) K < eta) := by
  rcases periodic_mixed_codimension_positive_package with
    ⟨hzero, hselection, hcollapsed, hambient, _hfinite, _hrescaled, _hlimit1, _hlimit2⟩
  refine ⟨hzero, hselection, hcollapsed, hambient, ?_, ?_⟩
  · intro q
    exact VPSP.P1RadialFixedAtlasQuantitativeRemainder.summable_positiveCausticFixedAtlasDisplayedComplexity q
  · intro q radius remainder overlap hradius hremainder hoverlap
    exact escaping_fixedAtlas_complexity_failure_and_actual_nonTightness
      q radius remainder overlap hradius hremainder hoverlap

end

end VPSP.P1ConcreteRouteClosure

#print axioms VPSP.P1ConcreteRouteClosure.concrete_nonproper_posterior_route
