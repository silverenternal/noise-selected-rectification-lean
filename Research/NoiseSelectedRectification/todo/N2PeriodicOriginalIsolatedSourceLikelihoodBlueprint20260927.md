# Genuine likelihood on original isolated least-grid sources

`N2PeriodicOriginalIsolatedSourceLikelihood20260927.lean` integrates the actual
`residualGaussianLikelihood periodicNSRSSkeleton epsilon` against the actual
periodic standard Gaussian prior over `originalIsolatedGridTruncatedTube r`.
This tube is the countable union of the literal least-grid source at each
isolated root intersected with the matching physical `r`-ball.  Its
measurability follows from the openness of the original reciprocal-grid
sources.

The new rank-two theorem bounds the likelihood integral by the explicit
finite lattice coefficient times `r²` for every positive noise and
`0 < r ≤ 1/4`.  The matching-scale corollary sets `r = epsilon`, yielding an
`O(epsilon²)` contribution from these genuine original-source neighborhoods.
The proof uses the pointwise bound `residualGaussianLikelihood ≤ 1` and the
previously checked physical Gaussian-prior charge.  Global likelihood
integrability is proved directly from continuity and the bound by one;
there is no equality asserted between explicit cells and canonical sources.

The subsequent
`N2PeriodicOriginalIsolatedFullSourceLikelihoodBlueprint20260927.md`
charges the entire original source union using the canonical half-radius and
uniform residual error bound.  Neither result identifies a selected-cell
`G_q` density or proves a common positive source radius.
