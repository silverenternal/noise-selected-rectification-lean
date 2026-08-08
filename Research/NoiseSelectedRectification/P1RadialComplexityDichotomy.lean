import Research.NoiseSelectedRectification.P1RadialFixedAtlasQuantitativeRemainder
import Research.NoiseSelectedRectification.P1RadialLimitingMeasure
import Research.NoiseSelectedRectification.P1RadialLiteralCoareaCoefficient
import Research.NoiseSelectedRectification.P1EscapingPosteriorNonTightness
import Research.NoiseSelectedRectification.P1EscapingTubeComplexity

/-!
# A realised Gaussian-posterior complexity dichotomy

This file records the strongest conclusion currently justified by the two
fully explicit P1 witnesses.

* The radial-twist model has a literal fixed-atlas complexity tail with the
  circle-length Gaussian factor, and its **actual ambient posterior** has a
  probability-law limit.
* The escaping scalar model has the corresponding zero-dimensional
  Gaussian-prior-over-slope complexity divergent for every genuine fixed
  atlas, and its **actual normalized posterior** loses all compact mass along
  an explicit positive-noise sequence.

The two statements use the same geometric ingredients: prior mass on a clean
fibre component, normal derivative scale, chart radius, remainder cost and
cover multiplicity. They are a realised positive/negative sharpness pair,
not a theorem that finite displayed complexity is necessary and sufficient
for every nonlinear countably stratified fibre. In particular, this module
does not close the general P1 target.
-/

namespace VPSP.P1RadialComplexityDichotomy

open Filter Topology MeasureTheory Set
open VPSP.P1RadialFixedAtlasQuantitativeRemainder
open VPSP.P1RadialLimitingMeasure
open VPSP.P1RadialLiteralCoareaCoefficient
open VPSP.P1RadialIntrinsicGeometry
open VPSP.RadialTwistCausticRadiusSummability
open VPSP.P1PlanarPosteriorLaw
open VPSP.P1EscapingPosteriorNonTightness
open VPSP.P1EscapingPosteriorModel
open VPSP.P1EscapingPosteriorCounterexample
open VPSP.P1EscapingTubeComplexity

noncomputable section

/-- The positive radial witness simultaneously has a finite literal
fixed-atlas complexity tail and a weak posterior-law limit on the ambient
plane. The second conjunct is a statement about the exact likelihood
quotient `midpointPosteriorTestExpectation`, not a branch-label proxy. -/
theorem radial_fixedAtlas_complexity_and_actual_posterior_limit
    (q : ℕ) (test : (ℝ × ℝ) → ℝ) (hcontinuous : Continuous test)
    (bound : ℝ) (hbound : ∀ x : ℝ × ℝ, ‖test x‖ ≤ bound) :
    Summable (positiveCausticFixedAtlasDisplayedComplexity q) ∧
      Tendsto (midpointPosteriorTestExpectation test)
        (𝓝[>] (0 : ℝ)) (𝓝 (∫ x, test x ∂radialLimitingMeasure)) := by
  constructor
  · exact summable_positiveCausticFixedAtlasDisplayedComplexity q
  · exact midpointPosteriorTestExpectation_tendsto_radialLimitingMeasure
      test hcontinuous bound hbound

/-- The positive radial family realizes all three non-vacuous components of
the proposed P1 mechanism on one actual nonlinear posterior: its displayed
coefficient is literally the Euclidean `π/J` circle coefficient, its
fixed-atlas complexity is summable, and the normalized ambient posterior has
the stated limit.  This is a witness-level sharpness datum, not a claim that
the same implication holds for every clean fibre. -/
theorem radial_literal_piOverJ_complexity_and_actual_posterior_limit
    (n q : ℕ) (test : (ℝ × ℝ) → ℝ) (hcontinuous : Continuous test)
    (bound : ℝ) (hbound : ∀ x : ℝ × ℝ, ‖test x‖ ≤ bound) :
    radialPiOverJCircleCoefficient Real.pi
        (positiveCausticRadius Real.pi n) =
      positiveCausticGaussianCoefficient Real.pi n ∧
      Summable (positiveCausticFixedAtlasDisplayedComplexity q) ∧
      Tendsto (midpointPosteriorTestExpectation test)
        (𝓝[>] (0 : ℝ)) (𝓝 (∫ x, test x ∂radialLimitingMeasure)) := by
  refine ⟨radialPiOverJCircleCoefficient_eq_positiveCausticGaussianCoefficient n, ?_⟩
  exact radial_fixedAtlas_complexity_and_actual_posterior_limit
    q test hcontinuous bound hbound

/-- The escaping witness realizes the opposite side of the same displayed
fixed-atlas complexity accounting. No positive radii, nonnegative remainder
field, and genuine cover multiplicity can make its zero-dimensional
complexity summable; moreover this failure is seen in the normalized Gaussian
posterior itself, which eventually assigns arbitrarily little mass to every
fixed compact set along the explicit noise schedule. -/
theorem escaping_fixedAtlas_complexity_failure_and_actual_nonTightness
    (q : ℕ) (radius remainder overlap : ℕ → ℝ)
    (hradius : ∀ n, 0 < radius n)
    (hremainder : ∀ n, 0 ≤ remainder n)
    (hoverlap : ∀ n, 1 ≤ overlap n) :
    ¬ Summable (escapingDisplayedAtlasComplexityTerm q radius remainder overlap) ∧
      ∀ (K : Set ℝ), IsCompact K → ∀ ⦃eta : ℝ⦄, 0 < eta →
        ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
          escapingPosteriorMass (escapingNoise N) K < eta := by
  constructor
  · exact not_summable_escapingDisplayedAtlasComplexityTerm
      q radius remainder overlap hradius hremainder hoverlap
  · intro K hK eta heta
    exact compact_posterior_mass_eventually_lt_of_isCompact K hK heta

/-- A compactness witness makes the negative conclusion incompatible with a
putative tight probability-law limit along the escaping schedule. This is an
explicit operational reading of the preceding theorem: the negative side is
not merely failure of a dominated-convergence proof. -/
theorem escaping_compact_mass_can_be_forced_below_half
    (K : Set ℝ) (hK : IsCompact K) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      escapingPosteriorMass (escapingNoise N) K < (1 / 2 : ℝ) := by
  exact compact_posterior_mass_eventually_lt_of_isCompact K hK (by norm_num)

end

end VPSP.P1RadialComplexityDichotomy

#print axioms
  VPSP.P1RadialComplexityDichotomy.radial_fixedAtlas_complexity_and_actual_posterior_limit
#print axioms
  VPSP.P1RadialComplexityDichotomy.radial_literal_piOverJ_complexity_and_actual_posterior_limit
#print axioms
  VPSP.P1RadialComplexityDichotomy.escaping_fixedAtlas_complexity_failure_and_actual_nonTightness
#print axioms
  VPSP.P1RadialComplexityDichotomy.escaping_compact_mass_can_be_forced_below_half
