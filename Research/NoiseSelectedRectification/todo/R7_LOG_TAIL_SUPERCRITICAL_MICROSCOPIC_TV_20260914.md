# R7 exact log-tail supercritical microscopic normal law

Status: **conventional proof complete for the displayed exact family;
unaudited as a new R7 strengthening and priority unverified.** This record
does not assert novelty, firstness, general-tail stability, an NSR-S result,
or submission readiness.

## Statement

Let `X,Y` be independent standard normal variables, fix `alpha>1/2`, and put

```text
a_alpha(x) = exp(-x^2/2) (1+x^2)^alpha,
F_alpha(x,y) = a_alpha(x)y.
```

Let `P_(alpha,epsilon)` be the probability law whose density relative to the
original Gaussian-product law is proportional to

```text
exp(-F_alpha(X,Y)^2/(2 epsilon^2)).
```

Then, as `epsilon -> 0`,

```text
(X, F_alpha(X,Y)/epsilon)  ->_TV  p_alpha(x) dx tensor N(0,1),
```

where

```text
p_alpha(x) = (1+x^2)^(-alpha) / B(1/2, alpha-1/2).
```

The convergence is on `R^2` with respect to Lebesgue measure. The first
coordinate is the supercritical R7 limit already proved in
`manuscript/r2_beta_phase/log_tail_section.tex`; the new content of this
atom is the simultaneous scaled normal coordinate.

## Exact density calculation

Write `phi(z)=(2*pi)^(-1/2) exp(-z^2/2)` and introduce

```text
w = a_alpha(x)y/epsilon.
```

For each fixed `x`, `a_alpha(x)>0`, hence `dy=epsilon dw/a_alpha(x)`. Before
normalization, the density in `(x,w)` is

```text
phi(x) phi(epsilon*w/a_alpha(x))
exp(-w^2/2) epsilon/a_alpha(x).
```

The defining form of `a_alpha` gives the exact cancellation

```text
phi(x)/a_alpha(x) = (2*pi)^(-1/2)(1+x^2)^(-alpha).
```

Set

```text
b_alpha(x) = (1+x^2)^(-alpha) / B(1/2,alpha-1/2),
r_epsilon(x,w) = exp(-epsilon^2*w^2/(2*a_alpha(x)^2)).
```

Since `phi(epsilon*w/a_alpha(x))=(2*pi)^(-1/2)r_epsilon(x,w)`, the
unnormalized transformed density is

```text
epsilon B(1/2,alpha-1/2)/sqrt(2*pi)
  * b_alpha(x) phi(w) r_epsilon(x,w).                       (1)
```

This calculation is fibrewise and uses only the one-dimensional affine
change of variable in `y`; no global differentiability assumption beyond the
displayed explicit coefficient is needed.

## Normalization and total variation

Let `nu` be the probability measure on `R^2` with density

```text
b_alpha(x) phi(w).
```

The beta integral is finite because `alpha>1/2`, so `nu` is a probability
measure. Formula (1) says that the normalizing factor, after its explicit
constant is removed, is

```text
m_epsilon = integral r_epsilon d nu.
```

For every finite `(x,w)`, `a_alpha(x)>0` and therefore

```text
0 < r_epsilon(x,w) <= 1,       r_epsilon(x,w) -> 1.
```

Bounded convergence under the fixed probability measure `nu` yields

```text
m_epsilon -> 1.                                                   (2)
```

In particular, the exact density of `(X,F_alpha(X,Y)/epsilon)` under
`P_(alpha,epsilon)` is

```text
h_epsilon(x,w) = b_alpha(x) phi(w) r_epsilon(x,w) / m_epsilon.   (3)
```

It is a probability density for every `epsilon>0`, and (2) gives the
almost-everywhere limit

```text
h_epsilon(x,w) -> b_alpha(x) phi(w).                            (4)
```

The limit also integrates to one. Scheffe's lemma applied on `R^2` now
proves `||h_epsilon-b_alpha phi||_1 -> 0`, equivalently the stated
total-variation convergence.

## Consistency check with the evidence constant

Integrating (1) shows directly that

```text
Z_alpha(epsilon)
 = epsilon B(1/2,alpha-1/2) m_epsilon / sqrt(2*pi).
```

Thus (2) recovers the supercritical normalizer in the active exact-family
theorem. Integrating (3) in `w` instead gives its existing tilted `X`
marginal. These two projections check both normalizing factors in the joint
calculation.

## Boundary

The proof uses the integrable probability density `b_alpha`, so it is
specific to `alpha>1/2`. It supplies no conclusion for the critical or
subcritical R7 regimes, finite-tail perturbations, slowly varying tails, or
general noncompact fibres. It is also not an unscaled joint `(X,Y)` limit.
The latter coordinates have a different, `x`-dependent collapse scale.
