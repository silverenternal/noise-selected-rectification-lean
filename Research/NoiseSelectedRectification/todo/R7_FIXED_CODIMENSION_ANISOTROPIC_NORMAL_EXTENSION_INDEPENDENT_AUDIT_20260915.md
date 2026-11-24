# Independent audit: R7 anisotropic fixed-codimension extension

Date: 2026-09-15

Status: **passed for the displayed fixed-dimensional matrix family before
source integration.** This supplies no general-fibre, priority, originality,
Q2, or submission conclusion.

## Exact matrix reduction

Let `G=A^T A`, `t=|x|`, and `S=t^2/d-2L`. Direct Gaussian integration gives

```text
integral phi_d(y) exp(-exp(-t^2/d)|Ay|^2/(2 epsilon^2)) dy
= det(I + exp(-t^2/d) G/epsilon^2)^(-1/2).
```

Factoring `exp(-t^2/d)G/epsilon^2` yields

```text
epsilon^d exp(t^2/2) |det A|^(-1)
det(I + exp(S)G^(-1))^(-1/2).
```

Multiplication by the one-dimensional Gaussian density cancels
`exp(t^2/2)`. Thus the blueprint's `epsilon^d/sqrt(2 pi)` prefactor and
the absolute determinant weight are exact. The absolute value is necessary
because the real change-of-variables Jacobian is `|det A|`; no orientation
assumption is present or needed.

## Cutoff and two-branch constants

Put `R=det(I+exp(S)G^(-1))^(-1/2)`. From the singular lower bound,
`tr(G^(-1)) <= d/a0^2`, and the positive-semidefinite inequality
`1-det(I+Q)^(-1/2) <= tr(Q)/2` gives

```text
1-R <= d exp(S)/(2 a0^2)       (S <= 0).
```

Since `|det A|^(-1) <= a0^(-d)` and each lower-cutoff integral is at most
`d/T`, the two half-lines give

```text
D <= 2 * a0^(-d) * d/(2a0^2) * d/T
   = d^2 a0^(-(d+2))/T.
```

For `S >= 0`, determinant monotonicity gives

```text
R <= exp(-dS/2)|det A|,
```

so the determinant weight cancels. Each upper-cutoff half-line is at most
`1/T`, hence `J <= 2/T`. Finally the singular upper bound gives
`|det A|^(-1) >= a1^(-d)`, so the two branch cumulative mass satisfies
`B >= 2T/a1^d`. These three bounds yield exactly

```text
(D+J)/I <= [d^2 a0^(-(d+2))+2] a1^d/T^2.
```

## Joint-law and measurability check

The Borel map `A` has Borel inverse on `GL_d(R)` because inversion is
continuous there. Under
`w=exp(-t^2/(2d)) A_s(t)y/epsilon`, its absolute Jacobian is
`epsilon^d exp(t^2/2)|det A_s(t)|^(-1)`. The likelihood becomes the standard
`w` Gaussian density and the remaining factor is
`exp(-exp(S)|A_s(t)^(-1)w|^2/2)`. On the inner region, branchwise cumulative
mass based on `|det A_s|^(-1)` pushes its base measure to Lebesgue measure on
`(0,1)`. Tail clipping contributes mass `J/I`; comparing the inner finite
measure with product Lebesgue-by-standard-Gaussian gives TV at most
`(D+J)/I`. This verifies the stated joint-TV conclusion.

## Scalar specialization and disposition

For `A_s=b_s I_d`, all audited formulas reduce to
`|det A_s|^(-1)=b_s^(-d)`, the existing cutoff scale, and the existing TV
constant. The candidate has subsequently been integrated and replayed in
`R7_ANISOTROPIC_FIXED_CODIMENSION_JOINT_TV_INTEGRATION_REPLAY_20260915.md`.
This record remains the independent mathematical audit of the candidate, not
an independent audit of the assembled current source. A post-integration
audit remains required; R7 remains `priority_unverified`.
