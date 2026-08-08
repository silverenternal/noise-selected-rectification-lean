# Radial-Twist Core Posterior Gate

## Proved atom

`RadialTwistCorePosteriorGate.lean` isolates the exact conclusion available
after constructing the radial-core inverse. For `alpha < 1/18` and
`t in [0,1]`, it proves on the exact image `F_t(core)` that:

1. determinant-weighted restricted Lebesgue measure satisfies the exact
   change-of-variables identity;
2. the inverse-evaluated Jacobian denominator lies in
   `[1 - 3 alpha / 2, 1 + 3 alpha / 2]`; and
3. division by that denominator amplifies an arbitrary scalar numerator by at
   most `(1 - 3 alpha / 2)^{-1}`.

This is the minimal denominator gate needed by a density calculation. It uses
the exact core image and never claims that `F_t` is surjective on the plane.

## Deliberately unproved bridge

The result is not yet a posterior-density or Ornstein--Uhlenbeck heat-quotient
bound. Closing that bridge requires independent proofs of all of the following:

- an exact Radon--Nikodym formula for the Gaussian source density composed
  with the measurable core inverse;
- control of source points outside the core that may map into the same image
  set (the core inverse describes only the core contribution);
- a quantitative tail estimate compatible with that overlap, rather than the
  weaker fact that a caustic or exceptional set has measure zero;
- a uniformly positive convolved denominator for the full conditional law;
- numerator derivative and endpoint-uniform remainder estimates needed by the
  OU heat quotient.

A pointwise nonzero Jacobian, a null caustic, or an inverse on `F_t(core)` does
not imply any of these statements. Future work should first prove a restricted
Gaussian change-of-variables identity, then add the outside-core contribution
as a separate nonnegative measure and bound it with the existing Gaussian-tail
module. Only after that decomposition is quantitative should a heat-semigroup
quotient theorem be attempted.
