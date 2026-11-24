# R7 polynomial normal-coefficient phase: independent audit

Status: **passed for the displayed literal two-parameter Gaussian family.**
This independently checks
`R7_POLYNOMIAL_NORMAL_COEFFICIENT_PHASE_ATOM_20260914.md`, including its
joint total-variation statements. It establishes no priority, novelty,
general noncompact-fibre, or submission-readiness conclusion.

## Exact reduction

For every real `alpha,gamma` and finite `x`, direct multiplication gives

```text
exp(-x^2/2) (1+x^2)^alpha (1+x^2)^gamma
  = exp(-x^2/2) (1+x^2)^(alpha+gamma).
```

Thus, with `beta=alpha+gamma`, the likelihood, unnormalized tilted measure,
normalizer, and normalized law agree pointwise for every positive `epsilon`
with the literal `a_beta` family. The `beta=1/2` boundary is therefore
correct. This does not apply to a coefficient merely asymptotic or comparable
to `(1+x^2)^gamma`.

## Scalar constants

The one-dimensional calculation in
`manuscript/r2_beta_phase/log_tail_section.tex` gives

```text
Z_beta(epsilon) = epsilon K_L/sqrt(2*pi),
K_L = integral_0^infinity t^(-1/2) (1+t)^(-beta)
  (1 + exp(t - 2L - 2 beta log(1+t)))^(-1/2) dt.
```

Its checked limits are

```text
beta > 1/2: K_L -> B(1/2,beta-1/2),
beta = 1/2: K_L/A_L -> 1,
beta < 1/2: K_L/T_L^(1/2-beta) -> 1/(1/2-beta).
```

After the common `epsilon/sqrt(2*pi)` factor, these give exactly equations
(2), (4), and (6) in the atom. No factor of two is missing: the reduction
`t=X^2` already collects both Gaussian half-lines.

## Joint density and Scheffe checks

Put `phi(v)=(2*pi)^(-1/2) exp(-v^2/2)` and change fibres by
`w=a_beta(x)y/epsilon`. Since `a_beta(x)>0`, this is a measurable bijection
in `y`, with `dy=epsilon dw/a_beta(x)`. Direct multiplication gives the
unnormalized `(x,w)` density

```text
epsilon/sqrt(2*pi) (1+x^2)^(-beta) phi(w)
  exp(-epsilon^2 w^2/(2 a_beta(x)^2)).
```

The identity `phi(x)/a_beta(x)=(2*pi)^(-1/2)(1+x^2)^(-beta)` verifies both
the cancellation and all Gaussian constants.

For `beta>1/2`, division by the beta integral leaves base probability density
`p_beta(x) phi(w)`. Its residual multiplier is in `(0,1]` and tends to one
pointwise. Bounded convergence normalizes it, and Scheffe proves the stated
joint-TV limit.

For `beta<1/2`, the `x=sqrt(T_L)z` density is exactly

```text
sqrt(T_L) (1+T_L z^2)^(-beta) phi(w)
  exp(-epsilon^2 w^2/(2 a_beta(sqrt(T_L)z)^2)) / K_L.
```

The cutoff equation gives

```text
a_beta(sqrt(T_L)z)^2/epsilon^2
 = exp(T_L(1-z^2)) ((1+T_L z^2)/(1+T_L))^(2 beta).
```

It tends to infinity for fixed `0<abs(z)<1` and to zero for fixed
`abs(z)>1`. Along with `K_L/T_L^kappa -> 1/kappa`, this yields the a.e. limit
`kappa abs(z)^(-2 beta) 1_{abs(z)<1} phi(w)`. It is normalized because
`2*kappa/(1-2*beta)=1`, including negative `beta`; Scheffe therefore proves
the subcritical joint-TV conclusion.

For `beta=1/2`, the sign--`u=log(1+x^2)` map has per-sign factor
`h(u)/2`, `h(u)=(1-exp(-u))^(-1/2)`. Under `u=A_L r`, the exact normalized
density is

```text
A_L h(A_L r) phi(w) exp(-d_epsilon(A_L r) w^2/2)/(2 K_L),
d_epsilon(u)=exp(exp(u)-1-u-2L).
```

Since `exp(A_L)-1-A_L=2L`, this converges a.e. to
`(1/2) 1_{0<r<1} phi(w)`: the exponential parameter tends to zero inside
and infinity outside. With `K_L/A_L -> 1`, both are probability densities,
so Scheffe proves the critical joint-TV law and its fair sign factor.
The omitted sets `z=0`, `abs(z)=1`, `r in {0,1}`, and `w=0` are null.

## Scope and disposition

All requested algebraic, scalar, transformed-density, and Scheffe checks
pass. This is an exact re-expression of the literal one-parameter family
plus valid joint-coordinate refinements. It does not prove stability for
nonliteral coefficients, cover non-Gaussian or arbitrary noncompact-fibre
models, or supply a literature-priority claim.
