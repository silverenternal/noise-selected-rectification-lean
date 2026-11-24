# R7 bounded normal-coefficient stability: independent audit

Status: **passed for the stated fixed supercritical coefficient model;
priority remains unverified.** This is an independent read of
`R7_BOUNDED_NORMAL_COEFFICIENT_STABILITY_20260914.md`. It does not establish
general-tail stability, novelty, or submission readiness.

## Exact claim checked

For `alpha > 1/2` and Borel `c` satisfying
`0 < c_- <= c(x) <= c_+ < infinity`, set

```text
F_(alpha,c)(x,y) = exp(-x^2/2)(1+x^2)^alpha c(x)y.
```

The checked conclusion is

```text
Z^c_alpha(epsilon)/epsilon -> B_(alpha,c)/sqrt(2*pi),
(X,F_(alpha,c)(X,Y)/epsilon)
  ->_TV q_(alpha,c)(x) dx tensor N(0,1),
```

where `B_(alpha,c)=integral (1+x^2)^(-alpha)/c(x) dx` and `q_(alpha,c)`
is its normalized integrand.

## Checks

The lower and upper bounds on `c`, together with `alpha>1/2`, imply
`0 < B_(alpha,c) < infinity`. For every fixed finite `x`, the fibre map
`w=F_(alpha,c)(x,y)/epsilon` is an invertible measurable affine change in
`y` with Jacobian `epsilon/(a_alpha(x)c(x))`. The two Gaussian factors give
exactly one factor `(2*pi)^(-1/2)` after cancellation of
`exp(-x^2/2)` against `a_alpha(x)`, so the unnormalized transformed density
is

```text
epsilon B_(alpha,c)/sqrt(2*pi)
 * q_(alpha,c)(x) phi(w)
 * exp(-epsilon^2 w^2/(2a_alpha(x)^2 c(x)^2)).
```

The final multiplier is Borel, lies in `(0,1]`, and converges pointwise to
one. Bounded convergence under the fixed probability density
`q_(alpha,c)phi` gives the asserted normalizer. The resulting normalized
densities converge almost everywhere to that base density, so Scheffe's lemma
proves TV convergence on the two-dimensional space.

The proof correctly changes the limiting position density from `p_alpha` to
`q_(alpha,c)`. A nonconstant perturbation on a bounded set can change this
limit even when `c(x)` tends to a positive constant at infinity. The proof
therefore does not make the invalid claim that all finite-tail perturbations
preserve the original position law.

## Boundary

The proof does not cover `alpha <= 1/2`, epsilon-dependent coefficients,
coefficients that are not bounded away from zero, unbounded coefficients, or
general noncompact fibres. It may be integrated as an exact-family extension,
but needs a theorem-level literature comparison before being described as
original or first.
