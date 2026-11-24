# Full original isolated-source Gaussian likelihood

Atomic dependencies: the literal source definition comes from the original
least-grid COV selector; the radius-`≤1/2` and half-ball residual-error
lemmas come from `N2PeriodicCanonicalBallProjection20260927.lean`; the
Gaussian lattice charge comes from
`N2PeriodicOriginalIsolatedSourceCharge20260927.lean`; the shell integration
is `N2RestrictedSublevelGaussianTail20260926.lean`. The result would fail
at this proof boundary if original sources escaped the common half-ball or
the F-side residual did not control distance to their own root; a source
radius lower bound is not used.

`N2PeriodicOriginalIsolatedFullSourceLikelihood20260927.lean` removes the
physical-radius truncation from the preceding source likelihood theorem.
`originalIsolatedGridFullSource` is the countable union of the **literal**
least reciprocal-grid COV sources at all isolated roots.

The checked route uses two already proved geometric facts about the actual
canonical sources.  `periodic_isolated_canonical_radius_le_half` bounds every
source radius by `1/2`.  On that whole half-ball,
`periodic_isolated_halfBall_center_dist_le_three_residual` bounds the distance
to its own root by three times the true residual norm.  Thus the part of the
full source union where residual norm is at most `t` lies in the previously
charged truncated union with radius `4t`.  For `0 < t ≤ 1/16`, its standard
Gaussian prior mass is bounded by the explicit finite lattice constant
times `16t²`.

The restricted Gaussian shell theorem converts that physical sublevel
charge into a bound for the **genuine residual Gaussian likelihood integral
over the entire original source union**, with an exponentially small
exterior term.  `originalIsolatedGridFullSource_likelihood_rankTwo` absorbs
that term and gives an explicit finite constant times `epsilon²` for every
`epsilon > 0`.  The estimate does not assume a uniform lower source radius,
periodic transport of Mathlib's chosen IFT neighborhoods, canonical
nonescape, or equality with explicit physical boxes.

This is a prior-times-likelihood charge of the full original isolated
sources.  It does not identify or integrate the original selected-cell
`G_q` Jacobian, and it does not claim that this source union equals the full
isolated part of the disjointified selected allocation.
