# R7 positive normal-rescaling Jacobian atom — 2026-09-23

Status: **passed as a reusable integral COV atom; concrete branchwise
pushforward remains open.**

## Certified statement

`R7ScalarPhysicalPosteriorObjects20260923.lean` now contains
`integral_comp_normalRescale`.  For arbitrary real-valued `h`, positive `a`,
and positive `eps`, Lean checks

\[
 \int_{\mathbb R}h(a y/\epsilon)\,dy
 = \frac{\epsilon}{a}\int_{\mathbb R}h(u)\,du.
\]

The proof rewrites `a*y/eps` as `(a/eps)*y`, invokes Mathlib's
`Measure.integral_comp_mul_left`, and discharges the coefficient identity
\( |(a/\epsilon)^{-1}|=\epsilon/a \) from positivity.  The theorem carries
no unrecorded integrability hypothesis because the Bochner-integral scaling
identity used by Mathlib has that generality.

`integral_comp_scalarPhysicalNormalCoordinate` then instantiates it at the
literal R7 coefficient and `eps = exp(-L)`.  Its positivity is discharged
directly from the displayed definition
`exp(-x²/2) * (1+x²)^beta`; no branch-sign convention is hidden in this
particular normal-coordinate factor.

Focused replay:

```sh
lake env lean Research/NoiseSelectedRectification/R7ScalarPhysicalPosteriorObjects20260923.lean
```

passed.  Its printed axiom boundary is exactly `propext`,
`Classical.choice`, and `Quot.sound`; it has no `sorryAx`.

## R7 use and boundary

On a fixed nonzero square/sign branch, the scalar coefficient
`a_beta(σ√t)` is positive, so this gives the reciprocal normal-coordinate
Jacobian for `u = a_beta(σ√t)y / exp(-L)`.  It is one of the four explicit
branch-aware COV obligations.

This is not a weighted `Measure.map` equality.  The remaining work must
insert the actual branch density, combine this atom with the checked square
Jacobian, and prove equality on arbitrary Borel target sets before the
physical posterior can be transported to the coordinate law.
