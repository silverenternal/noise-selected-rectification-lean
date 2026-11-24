# R7 fixed-matrix polynomial phase evidence (2026-09-15)

Status: **complete conventional proof for the displayed exact family; pending
independent audit.** This record proves only the fixed finite-dimensional
Gaussian statement below. It does not alter the active manuscript or ledger,
and it does not establish a general noncompact-fibre result, novelty,
priority, Q2 fit, or submission readiness.

## Statement and exact reduction

Fix `d >= 1`, `beta in R`, and `A in GL_d(R)`. Let `X in R` and
`Y in R^d` be independent standard Gaussians and set

```text
a(x) = exp(-x^2/(2d)) (1+x^2)^beta,
F(x,y) = a(x) A y.
```

For `0 < epsilon < 1`, let `P_(epsilon)` be the normalized law obtained by
weighting the standard product Gaussian law by
`exp(-|F(X,Y)|^2/(2 epsilon^2))`, and denote its normalizer by `Z(epsilon)`.
Put

```text
L = log(1/epsilon),                 q = d beta,
S_L(t) = t/d - 2L - 2 beta log(1+t),
w_q(t) = t^(-1/2)(1+t)^(-q),        C = A^T A,
D_A(s) = det(I_d + exp(s) C^(-1))^(-1/2).
```

Then, exactly,

```text
Z(epsilon) = epsilon^d /(sqrt(2 pi) |det A|) K_(A,L),
K_(A,L) = integral_0^infinity w_q(t)D_A(S_L(t)) dt.             (1)
```

Indeed, at `t=x^2`, integration in `Y` yields

```text
det(I_d + exp(-S_L(t)) C)^(-1/2).
```

Factoring `exp(-S_L(t))C` from this determinant gives

```text
det(I_d + exp(-S_L(t))C)^(-1/2)
 = exp(d S_L(t)/2)|det A|^(-1)D_A(S_L(t)).                       (2)
```

Since

```text
exp(d S_L(t)/2) = epsilon^d exp(t/2)(1+t)^(-q),
```

the factor `exp(t/2)` cancels the one-dimensional Gaussian density.  The two
signs of `x` and `t=x^2` then give

```text
integral_R (1+x^2)^(-q)D_A(S_L(x^2)) dx
 = integral_0^infinity w_q(t)D_A(S_L(t))dt,
```

which proves (1), including its `sqrt(2 pi)` and `|det A|` factors.

## Matrix cutoff estimates

For every `s <= 0`, positive-semidefinite determinant monotonicity and
`1-det(I+Q)^(-1/2) <= tr(Q)/2` give

```text
0 <= 1-D_A(s) <= exp(s) tr(C^(-1))/2.                            (3)
```

For `s >= 0`, factor `exp(s)C^(-1)` instead to obtain

```text
D_A(s) = exp(-ds/2)|det A| det(I_d+exp(-s)C)^(-1/2)
         <= |det A|exp(-ds/2).                                  (4)
```

These bounds are sufficient for all nonintegrable cutoff estimates below.

## Root scale

When `q <= 1/2`,

```text
S_L'(t) = 1/d - 2 beta/(1+t) > 0  for t>0.
```

Here equality can occur at the endpoint only when `q=1/2`.  Since
`S_L(0)=-2L<0` and `S_L(t)->infinity`, there is a unique positive root
`T_L`. It obeys

```text
T_L = 2dL + 2q log(1+T_L),
T_L/(2dL) -> 1.                                                   (5)
```

For completeness, (5) first gives `T_L=O(L)` by evaluating the root equation
at fixed positive multiples of `L` (with the sign of `q` handled directly),
then `log(1+T_L)=o(L)`.  At `q=1/2`, it further gives

```text
T_L = 2dL + log(2dL) + o(1).                                    (6)
```

## Normalizer trichotomy

### Integrable phase: `q > 1/2`

The weight `w_q` is integrable, `0 < D_A <= 1`, and for every fixed `t`,
`S_L(t)->-infinity`. Dominated convergence in (1) gives

```text
K_(A,L) -> integral_0^infinity t^(-1/2)(1+t)^(-q)dt
         = B(1/2,q-1/2).                                        (7)
```

### Critical phase: `q=1/2`

Write `H_L=log(1+T_L)` and `r(t)=t-log(1+t)`. The root identity gives

```text
S_L(t) = (r(t)-r(T_L))/d.                                       (8)
```

The substitution `u=log(1+t)` gives

```text
integral_0^T w_(1/2)(t)dt
 = integral_0^(log(1+T)) (1-exp(-u))^(-1/2)du
 = log(1+T)+O(1),                                                (9)
```

because `(1-exp(-u))^(-1/2)-1` is integrable on `(0,infinity)`.

The deficit below the root is bounded uniformly.  On `[0,1]`, (3) and (8)
give an exponentially small bound in `T_L`. On `[1,T_L]`,
`r'(t)=t/(1+t)>=1/2` and `w_(1/2)(t)<=1/t<=1`, so (3) implies

```text
integral_1^T w_(1/2)(t)(1-D_A(S_L(t)))dt
 <= tr(C^(-1))/2 integral_1^T exp(-(T-t)/(2d))dt = O_(A,d)(1).
```

Above the root, (4), `r'(t)>=1/2` for `t>=T_L>=1`, and
`w_(1/2)(t)<=1/t<=1` give

```text
integral_T^infinity w_(1/2)(t)D_A(S_L(t))dt
 <= |det A| integral_T^infinity exp(-(t-T)/(4))dt = O_A(1).     (10)
```

Together with (9), this proves

```text
K_(A,L) = H_L + O_(A,d)(1).                                     (11)
```

### Subcritical phase: `q < 1/2`

Set `kappa=1/2-q>0`. Regular variation gives

```text
I(T):=integral_0^T w_q(t)dt ~ T^kappa/kappa.                    (12)
```

Fix `0<delta<1/2`. From the root equation, uniformly for
`0<=t<=(1-delta)T_L`,

```text
S_L(t) <= -delta T_L/d + 2|beta|log(1+T_L).                     (13)
```

Equations (3), (12), and (13) make the soft-cutoff loss on that interval
`o(T_L^kappa)`.  The remaining inner strip has relative unweighted mass

```text
[I(T_L)-I((1-delta)T_L)]/T_L^kappa
 -> [1-(1-delta)^kappa]/kappa.                                  (14)
```

For sufficiently large `L`, `S_L'(t)>=1/(2d)` for `t>=T_L`, including the
case `beta<0`. Thus (4) gives a bound by a fixed exponential in `t-T_L`.
Since

```text
w_q(T_L+u) = O_q(T_L^(-q-1/2)(1+u)^max(-q-1/2,0)),
```

the outer tail is

```text
integral_T^infinity w_q(t)D_A(S_L(t))dt
 = O_(A,d,q)(T_L^(-q-1/2)) = o(T_L^kappa).                      (15)
```

Letting `delta` decrease to zero in the lower and upper estimates from
(13)--(15) proves

```text
K_(A,L) ~ T_L^kappa/kappa.                                      (16)
```

Combining (1), (7), (11), and (16) establishes all three claimed evidence
constants:

```text
q>1/2:  Z/epsilon^d -> B(1/2,q-1/2)/(sqrt(2 pi)|det A|),
q=1/2:  Z/(epsilon^d H_L) -> 1/(sqrt(2 pi)|det A|),
q<1/2:  Z/(epsilon^d T_L^kappa) -> 1/(kappa sqrt(2 pi)|det A|).
```

## Exact fibre Jacobian and joint-TV limits

Set `W=F(X,Y)/epsilon`. The fibrewise map is invertible for every `x`, with

```text
y = epsilon a(x)^(-1)A^(-1)w,
dy = epsilon^d exp(x^2/2)(1+x^2)^(-q)|det A|^(-1)dw.
```

After division by (1), the exact density of `(X,W)` is

```text
f_(A,L)(x,w) = K_(A,L)^(-1)(1+x^2)^(-q)phi_d(w)
  exp(-exp(S_L(x^2))|A^(-1)w|^2/2).                             (17)
```

It is a probability density by construction.

In the integrable phase, (7) and pointwise convergence of the last factor in
(17) give the probability-density limit

```text
(1+x^2)^(-q)phi_d(w)/B(1/2,q-1/2).
```

Scheffe's lemma gives total-variation convergence of `(X,W)` to the product
of the stated `x` law and `N_d(0,I_d)`.

At criticality, use `s=sgn(x)` and `u=log(1+x^2)/H_L`. On each sign branch,
the pushforward density is exactly

```text
H_L /(2K_(A,L)sqrt(1-exp(-H_Lu))) phi_d(w)
 exp(-exp(S_L(exp(H_Lu)-1))|A^(-1)w|^2/2),  u>0.                (18)
```

By (8), the final exponential tends to one for `0<u<1`, and to zero for
`u>1` outside the null set `w=0`. By (11), (18) converges almost everywhere
to

```text
(1/2) 1_(0,1)(u) phi_d(w).
```

This is a unit-mass density on `{ -1,+1 } x (0,infinity) x R^d`; Scheffe
therefore proves the displayed critical joint-TV limit.

In the subcritical phase, set `z=x/sqrt(T_L)`. Formula (17) becomes

```text
sqrt(T_L)/K_(A,L) (1+T_L z^2)^(-q)phi_d(w)
 exp(-exp(S_L(T_Lz^2))|A^(-1)w|^2/2).                           (19)
```

Subtracting the root equation shows that the final exponential tends to one
when `0<|z|<1` and to zero when `|z|>1`, again outside the null set `w=0`.
By (16), the density in (19) converges almost everywhere to

```text
kappa |z|^(-2q)1_(|z|<1)phi_d(w).
```

Its mass is one because
`integral_(-1)^1 kappa|z|^(-2q)dz=1`. Scheffe's lemma proves the
subcritical joint-TV limit.

## Finite falsification and specialization checks

1. If `A=I_d`, equations (1) and (17) reduce term-for-term to the active
   fixed-codimension polynomial-phase proof.
2. If `beta=0`, then `q=0`, `T_L=2dL`, and the subcritical constant becomes
   `2/(sqrt(2 pi)|det A|)`. This agrees with the static equal-branch
   specialization of the existing anisotropic fixed-codimension result.
3. For `A=cI_d` with `c>0`, direct rescaling of the normal variable gives
   the required evidence factor `c^(-d)=|det A|^(-1)`. This rejects the
   opposite determinant convention.
4. For `d=2`, `beta=1/4`, and `A=diag(1,2)`, `q=1/2`, so the theorem is
   critical. With the same matrix and `beta=1/2`, `q=1`, so it is
   integrable. This rejects a dimension-independent critical exponent.
5. If `A=diag(1,0)` in dimension two, the map is singular, only one normal
   coordinate is constrained, and the evidence has order `epsilon` rather
   than `epsilon^2`. This falsifies extension beyond `GL_d(R)`.

## Boundary and remaining work

No unresolved analytic gap was found in the stated fixed-matrix proof. The
remaining required step is an independent adversarial audit of the exact
determinant reduction, both cutoff estimates, critical-coordinate Jacobian,
and subcritical target mass. Until that audit and a separate integration
decision occur, this is evidence only; it must not be represented as an
active manuscript theorem or as a priority result.
