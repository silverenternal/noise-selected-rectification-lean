# R7 critical bounded normal-coefficient stability atom

Status: **conventional proof complete for the stated exact family; no
priority or general-tail claim.**

## Exact statement

Let `a(x)=exp(-x^2/2)(1+x^2)^(1/2)` and let `c` be Borel with

```text
0 < c_- <= c(x) <= c_+ < infinity,
c(x) -> c_infinity in (0,infinity) as |x| -> infinity.
```

For the Gaussian-product model tilted by
`exp(-(a(X)c(X)Y)^2/(2 epsilon^2))`, define `L=log(1/epsilon)`, let
`T_L-log(1+T_L)=2L`, and put `A_L=log(1+T_L)`.  Then

```text
Z^c(epsilon)/(epsilon A_L) -> 1/(sqrt(2*pi)c_infinity),
```

so the critical `epsilon log log(1/epsilon)` normalizer **does contain** the
factor `1/c_infinity`.  With

```text
R_L = log(1+X^2)/A_L,
W_epsilon = a(X)c(X)Y/epsilon,
```

the full escaped-coordinate law obeys

```text
(sign X, R_L, W_epsilon)
  ->_TV Unif{-1,+1} tensor Unif(0,1) tensor N(0,1).
```

Thus the logarithmic escape-coordinate TV law remains the same under a
common positive finite tail coefficient, although the evidence coefficient
changes.  The statement is stronger than a marginal escape-law assertion,
because it includes the normalized normal coordinate.

## Proof DAG

```text
fixed c, positive bounds, common tail limit
  -> exact Y integration and sign/t/u coordinates
  -> constant-tail comparison H_(epsilon,b) = A_L/b + o(A_L)
  -> tail squeeze K_epsilon/A_L -> 1/c_infinity
  -> normalizer asymptotic
  -> exact (sign, R_L, W_epsilon) density
  -> a.e. density limit
  -> Scheffe total variation
```

The complete conventional proof is in
`manuscript/r2_beta_phase/log_tail_critical_coefficient_stability_standalone.tex`.
Its essential exact identity is

```text
K_epsilon = sum_sign integral_0^infinity
  h(u)/(2 sqrt(c(sign sqrt(exp(u)-1))^2 + d_epsilon(u))) du,
```

where `h(u)=(1-exp(-u))^(-1/2)` and
`d_epsilon(u)=exp(exp(u)-1-u-2L)`.  On the tail it is squeezed between the
two constant-coefficient integrals.  Their cutoff parameters differ from the
literal cutoff only by `O(1)`, hence they have the same `A_L` scale.

## Scope boundary

The common two-sided limit is material.  If the limits on the positive and
negative tails differ, the same argument gives sign weights proportional to
their reciprocal tail constants, so a fair-sign conclusion would be false in
general.  This atom does not cover epsilon-dependent coefficients, a tail
coefficient tending to zero or infinity, coefficients without a tail limit,
or general noncompact fibres.  No source comparison, novelty, firstness, or
submission-readiness conclusion follows from this exact-family proof.
