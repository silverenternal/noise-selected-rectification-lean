import Research.NoiseSelectedRectification.P1EscapingPosteriorMeasureTightness

/-!
# Aligned sharpness boundary for uniformly-separated profile posterior selection

This module records the exact logical contrast used in the manuscript.  The
positive theorem concerns the uniformly-separated profile class and is proved
analytically in `P1_UNIFORMLY_SEPARATED_PROFILE_THEOREM.md`; the negative theorem is an
*actual*, normalized posterior family for one smooth residual outside that
class.  The point is deliberately narrow: local regularity at each root does
not itself supply the global Gaussian-weighted allocation/tightness control
which uniformly separated geometry supplies.

No converse for arbitrary noncompact fibres is claimed here.
-/

namespace VPSP.P3PeriodicProfileSharpness

open MeasureTheory ProbabilityTheory Set
open VPSP.P1EscapingPosteriorCounterexample
open VPSP.P1EscapingPosteriorMeasureTightness

noncomputable section

/-- The negative residual is globally smooth. -/
theorem escaping_residual_is_smooth : ContDiff ℝ ⊤ escapingForward :=
  contDiff_escapingForward

/-- Every lattice root in the escaping example is locally regular. -/
theorem escaping_integer_roots_are_regular (n : ℤ) :
    deriv escapingForward (n : ℝ) ≠ 0 :=
  deriv_escapingForward_int_ne_zero n

/-- Despite global smoothness and regularity of every integer root, the
explicit family of normalized finite-noise posteriors is not tight.  This is
the formal sharpness statement behind the global-control hypothesis of the
uniformly-separated profile theorem. -/
theorem local_regular_roots_do_not_imply_global_posterior_tightness :
    ¬ IsTightMeasureSet (Set.range escapingPosteriorSequence) :=
  not_isTightMeasureSet_range_escapingPosteriorSequence

end

end VPSP.P3PeriodicProfileSharpness

#print axioms VPSP.P3PeriodicProfileSharpness.escaping_residual_is_smooth
#print axioms VPSP.P3PeriodicProfileSharpness.escaping_integer_roots_are_regular
#print axioms VPSP.P3PeriodicProfileSharpness.local_regular_roots_do_not_imply_global_posterior_tightness
