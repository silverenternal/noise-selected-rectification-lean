# Two Distinct Posterior Singular Regimes

The radial-twist route contains two analytically different limits. They must
not be merged into one generic “posterior difficulty.”

## Interior small-noise caustic

At zero noise and midpoint time, `F_(1/2)` has a caustic circle. The formal
overlap theorem proves that an outside-core neighborhood maps into the exact
core image with positive Gaussian source mass. For small positive noise, the
correct asymptotic object is therefore a multibranch Laplace sum. A single
inverse Jacobian cannot represent the denominator or numerator.

`RadialPosteriorBranchGate.lean` makes the obstruction genuinely radial at
the pointwise kernel level. For the explicit outside caustic branch relative
to the core origin, the likelihood ratio tends to one as `c→0+`; OU
contraction does not exponentially eliminate it. A uniform positive-mass
neighborhood estimate is still required before drawing a posterior-mass
conclusion.

Required estimate: away from or through the caustic, retain every relevant
branch and control its posterior weight and velocity. The exact quotient error
is given by `PosteriorMultibranchQuotient.lean`.

## Terminal boundary layer

As `t→1`, the variance `(1-t)²c` collapses, but the deterministic centre tends
to the globally bijective radial twist `T_kappa`, not to the midpoint caustic
map. The obstruction here is different: fixed off-diagonal kernel lower bounds
fail, while a neighborhood of radius `O(1-t)` has the correct mass scale. The
response carries an additional `(1-t)⁻¹`, so the localized numerator must
cancel to first order.

Required estimate: expand around the unique terminal root at scale
`x=x_0+(1-t)xi`, prove local denominator mass and `O(1-t)` numerator
cancellation, and dominate the complement.

The local denominator part is now certified. The translated box has Gaussian
mass comparable to `(1-t)^2`, the explicit margin keeps it in the radial core,
and `RadialTwistLocalCorePosterior.lean` proves exact cancellation against the
kernel height. The remaining terminal work is the integrated numerator
quotient and domination of the complete complement.

The same Lean file proves terminal root uniqueness and positive separation of
every fixed distinct pair. It intentionally does not promote this pointwise
fact to uniform suppression over an unbounded outside set.
`PosteriorSeparationGate.lean` records the precise almost-everywhere
separation hypothesis that would yield this domination, so it cannot be
silently replaced by a source-tail estimate.

## Integration rule

The endpoint-ODE derivative needs both regimes:

```text
interior interval: multibranch/caustic estimate,
terminal layer: local approximate-identity estimate,
tail: all-orders Gaussian radial estimate.
```

No theorem may use the positive midpoint overlap to claim terminal
nonuniqueness, or use terminal bijectivity to erase the interior caustic. This
separation is a proof-design result, not a novelty claim.
