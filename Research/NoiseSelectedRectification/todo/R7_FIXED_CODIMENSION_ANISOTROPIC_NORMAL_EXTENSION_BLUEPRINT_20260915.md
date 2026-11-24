# R7 fixed-codimension anisotropic normal extension

Date: 2026-09-15

Status: **historical blueprint; integrated into the current R7 source and
reproducibly built.** The later assembled-source independent audit passed in
`R7_ASSEMBLED_EIGHTEEN_PAGE_INDEPENDENT_AUDIT_20260915.md`. It supplies no
priority, originality, Q2, or submission claim.

## Candidate theorem

Fix `d >= 1`. Let `X in R` and `Y in R^d` be independent standard Gaussians. For
each sign let `A_s(t)` be a Borel invertible `d x d` real matrix satisfying

```text
a0 |v| <= |A_s(t) v| <= a1 |v|,    0 < a0 <= a1 < infinity.
```

With `s(x)` the sign of `x`, set

```text
F(x,y) = exp(-x^2/(2d)) A_(s(x))(|x|) y,
T_L = sqrt(2d log(1/epsilon)),
D_s(M) = integral_0^M |det(A_s(t))|^(-1) dt.
```

The proposed exact-family extension is

```text
Z(epsilon) ~ epsilon^d / sqrt(2 pi)
             [D_+(T_L) + D_-(T_L)],

P(X>0) - D_+(T_L)/(D_+(T_L)+D_-(T_L)) -> 0.
```

Thus the sign limit exists exactly when the displayed determinant-weighted
cumulative ratio has a limit. With the clipped branchwise `|det(A_s)|^(-1)`
cumulative coordinate `U_epsilon` and `W_epsilon=F(X,Y)/epsilon`, the same
argument gives

```text
d_TV(Law(U_epsilon,W_epsilon), Unif(0,1) tensor N_d(0,I_d))
 <= [d^2 a0^(-(d+2)) + 2] a1^d / T_L^2.
```

## Exact reduction and proof obligations

Conditioning on `X` gives

```text
integral phi_d(y) exp(-exp(-t^2/d)|A_s(t)y|^2/(2 epsilon^2)) dy
= det(I + exp(-t^2/d) A_s(t)^T A_s(t)/epsilon^2)^(-1/2).
```

Factoring the matrix inside the determinant yields the exact half-line
representation

```text
Z(epsilon) = epsilon^d/sqrt(2 pi) sum_s I_s(L),
I_s(L) = integral_0^infinity |det(A_s(t))|^(-1)
         det(I + exp(S_L(t))(A_s(t)^T A_s(t))^(-1))^(-1/2) dt,
S_L(t)=t^2/d-2L.
```

Below the cutoff, `1-det(I+Q)^(-1/2) <= tr(Q)/2` for positive semidefinite
`Q`, so the inner deficit is at most `d exp(S_L(t))/(2a0^2)`. Above it,
the determinant factor is at most
`exp(-d S_L(t)/2) |det(A_s(t))|`; this cancels the outer determinant weight.
The existing cutoff estimates therefore give

```text
D <= d^2/(a0^(d+2) T_L),     J <= 2/T_L,
B := D_-(T_L)+D_+(T_L) >= 2 T_L/a1^d.
```

The change of variables
`w=exp(-t^2/(2d)) A_s(t)y/epsilon` has Jacobian
`epsilon^d exp(t^2/2) |det(A_s(t))|^(-1)`. It pushes the selected inner base
measure to Lebesgue measure in the cumulative coordinate and leaves the
standard `w` Gaussian. The same finite-measure comparison as the scalar
proof bounds TV by `(D+J)/I`, proving the stated constant.

## Falsification and specialization

The lower singular-value bound is essential for this proof: without it,
`tr((A^T A)^(-1))` need not have a uniform cutoff-deficit bound. The upper
bound is essential for the denominator lower bound `B >= 2T/a1^d`. Neither
may be silently replaced by pointwise invertibility.

For `A_s(t)=b_s(t) I_d`, `|det(A_s)|^(-1)=b_s(t)^(-d)` and the full statement
recovers exactly the currently integrated fixed-codimension theorem. This
finite specialization is the required check against a missing determinant,
sign, or power of `b_s`.

## Route decision

This extension is integrated into the active R7 manuscript. Its independent
derivation is recorded in
`R7_FIXED_CODIMENSION_ANISOTROPIC_NORMAL_EXTENSION_INDEPENDENT_AUDIT_20260915.md`.
The source-level integration/replay is
`R7_ANISOTROPIC_FIXED_CODIMENSION_JOINT_TV_INTEGRATION_REPLAY_20260915.md`.
The assembled-source audit is now recorded as passed in
`R7_ASSEMBLED_EIGHTEEN_PAGE_INDEPENDENT_AUDIT_20260915.md`. It is not a
general noncompact-fibre theorem and has no direct priority comparison yet.
