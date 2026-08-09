import Research.NoiseSelectedRectification.P2NSRSWitnessAudit
import Research.NoiseSelectedRectification.P1EscapingPosteriorMeasureTightness

/-!
# Realised NSR-S sharpness witness

N4 must be a statement about genuine normalized posteriors, not a divergent
formal Laplace series.  This node packages the smooth escaping residual, its
explicit regular integer fibre, the failure of every displayed fixed-atlas
complexity certificate, and the standard measure-theoretic non-tightness of
the actual posterior sequence.

It establishes sufficiency-sharpness only: it does not assert that the
specific NSR-S `G_q` integrand is necessary for every possible posterior law.
-/

namespace VPSP.P2NSRSRealisedSharpness

open MeasureTheory ProbabilityTheory
open VPSP.P1EscapingPosteriorCounterexample
open VPSP.P1EscapingPosteriorMeasureTightness
open VPSP.P1EscapingTubeComplexity
open VPSP.P2NSRSWitnessAudit

noncomputable section

/-- **Realised sharpness for the global NSR-S mechanism.**  The witness stays
globally smooth and locally regular at every integer root, but any honest
fixed-atlas displayed complexity sequence diverges and its real normalized
Gaussian posterior family is not tight along the explicit positive schedule.
Thus local regularity cannot replace a global complexity/nonescape mechanism.
-/
theorem realised_escaping_posterior_sharpness
    (q : ℕ) (radius remainder overlap : ℕ → ℝ)
    (hradius : ∀ n, 0 < radius n)
    (hremainder : ∀ n, 0 ≤ remainder n)
    (hoverlap : ∀ n, 1 ≤ overlap n) :
    ContDiff ℝ ⊤ escapingForward ∧
      (∀ x : ℝ, escapingForward x = 0 ↔ ∃ n : ℤ, x = (n : ℝ)) ∧
      (∀ n : ℤ, escapingForward (n : ℝ) = 0 ∧ deriv escapingForward (n : ℝ) ≠ 0) ∧
      ¬ Summable (escapingDisplayedAtlasComplexityTerm q radius remainder overlap) ∧
      ¬ IsTightMeasureSet (Set.range escapingPosteriorSequence) := by
  refine ⟨contDiff_escapingForward, escapingForward_eq_zero_iff, ?_, ?_,
    not_isTightMeasureSet_range_escapingPosteriorSequence⟩
  · intro n
    constructor
    · simpa using escapingForward_eq_zero_iff (n : ℝ) |>.mpr ⟨n, rfl⟩
    · exact deriv_escapingForward_int_ne_zero n
  · exact (escaping_complexity_failure_is_real_posterior_failure
      q radius remainder overlap hradius hremainder hoverlap).1

end

end VPSP.P2NSRSRealisedSharpness

#print axioms VPSP.P2NSRSRealisedSharpness.realised_escaping_posterior_sharpness
