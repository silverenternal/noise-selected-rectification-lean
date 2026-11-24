import Research.NoiseSelectedRectification.P1EscapingPosteriorMeasureTightness
import Research.NoiseSelectedRectification.P1EscapingTubeComplexity

/-!
# Clean Gaussian nonproper boundary atom

This module packages an already fully certified one-dimensional sharpness
model into one theorem-level boundary statement.  It is deliberately a P1
counterexample interface, rather than an attempt to encode the model as an
`NSRSFibreSkeleton`: the latter would require a separately verified bridge
from this scalar inverse problem to the declared NSR-S data structure.

The result isolates the precise logical point needed by the global theorem:
smooth regular local charts and a genuine Gaussian prior do not imply either
a summable global geometric budget or tightness of the normalized small-noise
posterior family.
-/

namespace VPSP.R5CleanGaussianNonproperBoundary

open MeasureTheory Set
open VPSP.P1EscapingPosteriorCounterexample
open VPSP.P1EscapingPosteriorModel
open VPSP.P1EscapingPosteriorMeasureTightness
open VPSP.P1EscapingTubeComplexity

noncomputable section

/-- The escaping model uses a strictly positive, integrable standard Gaussian
prior density at every source point. -/
theorem escaping_prior_is_genuine_gaussian_density :
    Integrable escapingPrior ∧ ∀ x : ℝ, 0 < escapingPrior x := by
  exact ⟨escapingPrior_integrable, escapingPrior_pos⟩

/-- Every integer is a regular zero of the actual smooth forward map.  This
is the local clean-chart part of the boundary example. -/
theorem escaping_integer_fibre_is_clean :
    ContDiff ℝ ⊤ escapingForward ∧
      (∀ n : ℤ, escapingForward (n : ℝ) = 0 ∧ deriv escapingForward (n : ℝ) ≠ 0) := by
  refine ⟨contDiff_escapingForward, ?_⟩
  intro n
  constructor
  · rw [escapingForward_eq_zero_iff]
    exact ⟨n, rfl⟩
  · exact deriv_escapingForward_int_ne_zero n

/-- A clean Gaussian model can fail both global ingredients needed for a
countable posterior law.  The first conjunct is failure of the physical
zero-dimensional branch budget; the second is failure of tightness for the
actual normalized posterior measures along the explicit positive schedule.

Consequently, local regularity plus residual localization cannot replace a
visible global `G_q`/nonescape condition in a nonproper setting. -/
theorem clean_gaussian_nonproper_boundary :
    ¬ Summable escapingReferenceTubeBudget ∧
      ¬ IsTightMeasureSet (Set.range escapingPosteriorSequence) := by
  exact ⟨escapingReferenceTubeBudget_not_summable,
    not_isTightMeasureSet_range_escapingPosteriorSequence⟩

/-- One compact theorem-level interface for the sharpness witness.  It joins
the actual Gaussian-prior fact, local clean geometry, and the two independent
global obstructions without inferring any unproved residual or NSR-S limit. -/
theorem exists_clean_gaussian_nonproper_boundary :
    (Integrable escapingPrior ∧ ∀ x : ℝ, 0 < escapingPrior x) ∧
    (ContDiff ℝ ⊤ escapingForward ∧
      ∀ n : ℤ, escapingForward (n : ℝ) = 0 ∧ deriv escapingForward (n : ℝ) ≠ 0) ∧
    (¬ Summable escapingReferenceTubeBudget ∧
      ¬ IsTightMeasureSet (Set.range escapingPosteriorSequence)) := by
  exact ⟨escaping_prior_is_genuine_gaussian_density,
    escaping_integer_fibre_is_clean, clean_gaussian_nonproper_boundary⟩

end

end VPSP.R5CleanGaussianNonproperBoundary

#print axioms VPSP.R5CleanGaussianNonproperBoundary.escaping_prior_is_genuine_gaussian_density
#print axioms VPSP.R5CleanGaussianNonproperBoundary.escaping_integer_fibre_is_clean
#print axioms VPSP.R5CleanGaussianNonproperBoundary.clean_gaussian_nonproper_boundary
#print axioms VPSP.R5CleanGaussianNonproperBoundary.exists_clean_gaussian_nonproper_boundary
