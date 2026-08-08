# Radial terminal outside tightness

`RadialTwistTerminalOutsideTightness.lean` closes the geometric denominator
atom that remained conditional in `PosteriorSeparationGate.lean`.

For a base point with a strict squared-radius margin inside the LC2 core, the
actual outside source branch is split into:

- a bounded part contained in a compact closed annulus; and
- an unbounded part whose standard-Gaussian mass is at most
  `exp (-R^2 / 2)`.

Injectivity of the terminal radial twist gives an attained positive target
separation on every nonempty compact annulus.  The exact contracted-centre
drift is at most `3 (1-t) ||x||`, so the separation persists uniformly near
`t=1` under an explicit inequality.  The bounded posterior denominator is
then controlled by `PosteriorSeparationGate`, while the tail denominator is
bounded by the global kernel height times `exp (-R^2 / 2)`.  The final Lean
theorem is an exact compact-plus-tail upper bound for the concrete outside
posterior denominator.

This does **not** finish endpoint rectification.  Moreover, the follow-up
`RadialTwistGlobalTerminalSeparation.lean` shows that the radius-preserving
radial family admits a sharper argument: the complete outside continuum is
uniformly separated near `t=1`, so no moving cutoff is required on the
denominator side.  A weighted numerator-cancellation estimate is still
required before taking the posterior quotient.  The module uses no `sorry`,
custom axiom, or `opaque` declaration.
