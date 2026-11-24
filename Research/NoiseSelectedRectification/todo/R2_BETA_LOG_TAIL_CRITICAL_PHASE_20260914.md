# R2 beta-log-tail critical phase: exact alpha classification

Status: **exact-family analysis proof completed; priority unverified.** The
material relative transition-strip and pushforward total-variation gaps found
in independent review are repaired in
`R2_BETA_LOG_TAIL_PROOF_REPAIR_20260914.md`; the review records its historical
findings and disposition. This is an exact two-dimensional Gaussian family,
not an NSR-S theorem or a novelty, priority, or publication claim.

## Model and exact one-dimensional reduction

Let `X,Y` be independent standard normal variables, let `alpha` be real, and
put

```text
a_alpha(x) = exp(-x^2/2) (1+x^2)^alpha,
F_alpha(x,y) = a_alpha(x)y,
Z_alpha(epsilon) = E exp(-F_alpha(X,Y)^2/(2 epsilon^2)),
L = log(1/epsilon).
```

Thus this is the original `beta=1/2` model with
`q(x)=alpha log(1+x^2)`, whose tail is unbounded unless `alpha=0`.  Integrate
out `Y`, set `t=x^2`, and write

```text
D_L(t) = [1 + exp(t-2L)(1+t)^(-2 alpha)]^(-1/2),
K_L = integral_0^infinity t^(-1/2)(1+t)^(-alpha)D_L(t) dt.
```

The exact identity is

```text
Z_alpha(epsilon) = epsilon K_L / sqrt(2 pi).                 (1)
```

Under the likelihood-tilted law of `X`, the sign is exactly fair and
independent of `T=X^2`, and `T` has density

```text
k_L(t) = t^(-1/2)(1+t)^(-alpha)D_L(t)/K_L,  t>0.             (2)
```

These identities fix all factors of two in the statements below.

## Exact-family classification

### Integrable tail: `alpha > 1/2`

```text
Z_alpha(epsilon)/epsilon
  -> B(1/2, alpha-1/2)/sqrt(2 pi).                            (3)
```

Moreover the tilted `X` law converges in total variation to the fixed
probability density

```text
p_alpha(x) = (1+x^2)^(-alpha) / B(1/2, alpha-1/2).            (4)
```

Thus a positive logarithmic correction to the shrinking normal scale is
already strong enough to eliminate the original critical escape.

### Borderline tail: `alpha = 1/2`

Let `T_L` be the unique positive solution of

```text
T_L - log(1+T_L) = 2L.                                       (5)
```

It has the explicit asymptotic location

```text
T_L = 2L + log(2L) + o(1).                                   (6)
```

Then

```text
Z_(1/2)(epsilon) / [epsilon log(1+T_L)]
  -> 1/sqrt(2 pi),                                           (7)
```

or, equivalently,

```text
Z_(1/2)(epsilon) ~ epsilon log log(1/epsilon)/sqrt(2 pi).
```

The latter display records the new `log log` factor; (7) is the more stable
normalization and supplies its exact coefficient.  The correct normalized
escape coordinate is logarithmic:

```text
(sgn X, R_L) -> TV Unif({-1,+1}) tensor Unif(0,1),
R_L = log(1+X^2)/log(1+T_L).                                 (8)
```

Here the limit is understood as the density `1_{0<r<1}` on the second
coordinate.  The ordinary scale `X/sqrt(T_L)` is not uniform: its mass keeps
a logarithmic radial profile, which is why (8), rather than a linear radial
rescaling, is necessary.

### Nonintegrable tail: `alpha < 1/2`

Set `kappa = 1/2-alpha > 0`, and let `T_L` be the unique positive solution
of

```text
T_L - 2 alpha log(1+T_L) = 2L.                               (9)
```

For every fixed `alpha<1/2`, including negative `alpha`,

```text
T_L = 2L + 2 alpha log(2L) + o(1),                            (10)
Z_alpha(epsilon) / [epsilon T_L^kappa]
  -> 1/(kappa sqrt(2 pi)).                                   (11)
```

Equivalently,

```text
Z_alpha(epsilon) ~ [2^kappa/(kappa sqrt(2 pi))]
                epsilon [log(1/epsilon)]^kappa.             (12)
```

The tilted law has the total-variation limit

```text
X/sqrt(T_L) -> TV rho_alpha,
rho_alpha(y) = kappa |y|^(-2 alpha) 1_{|y|<1}.                (13)
```

Equivalently, `(sgn X,X^2/T_L)` tends in TV to a fair sign and the
`Beta(kappa,1)` density `kappa v^(kappa-1)1_{0<v<1}`.  At
`alpha=0`, (11)--(13) recover the known literal critical law: `T_L=2L`,
`Z ~ 2 epsilon sqrt(L)/sqrt(pi)`, and
`X/sqrt(2L) -> Unif(-1,1)`.

## Proof

For `alpha<=1/2`, the logarithm of the reciprocal soft cutoff is

```text
S_L(t) = t - 2L - 2 alpha log(1+t).
```

Its derivative is positive for `alpha<1/2` and nonnegative for
`alpha=1/2`; hence (5) and (9) select the stated unique cutoff, and
`D_L(T_L)=2^(-1/2)`.  Substitution in the defining equation gives (6) and
(10), since `T_L/(2L)->1` and
`log(1+T_L)=log(2L)+o(1)`.

If `alpha>1/2`, `D_L(t)->1` and the integrand of `K_L` is dominated by
`t^(-1/2)(1+t)^(-alpha)`, which is integrable.  Dominated convergence gives
`K_L -> B(1/2,alpha-1/2)`.  The exact tilted `X` densities converge pointwise
to (4); Scheffe's lemma proves the TV conclusion.

Suppose `alpha<1/2`. On the coordinate `t=T_L v`, the cutoff tends at every
`v != 1` to `1_{v<1}`. The proof splits into
`[0,(1-delta)T_L]`, the relative transition strip
`[(1-delta)T_L,(1+delta)T_L]`, and `[(1+delta)T_L,infinity)`, then control the
normalized strip before sending `delta` to zero. This is done in
`R2_BETA_LOG_TAIL_PROOF_REPAIR_20260914.md`, equations (D)--(G): its relative
strip bound is `O_alpha(delta)` after normalisation and its exterior is
`o(T_L^kappa)`. Consequently,

```text
K_L / T_L^kappa -> integral_0^1 v^(kappa-1) dv = 1/kappa.    (14)
```

The exact density of `V_L=X^2/T_L` and its pointwise limit are given in the
repair file, equations (I)--(K). Scheffe's lemma then proves (13) after the
fair-sign square-root pushforward, rather than merely weak convergence.

At `alpha=1/2`, use instead

```text
r = log(1+t)/log(1+T_L),
t = (1+T_L)^r-1.
```

Below any `r<1`, the cutoff tends to one; the Jacobian calculation gives

```text
t^(-1/2)(1+t)^(-1/2) dt
 = [log(1+T_L)+o(log(1+T_L))] dr
```

locally uniformly on `0<r<1`. The outer and transition contributions require
a specified cutoff/transition estimate before one may conclude

```text
K_L = log(1+T_L)+O(1),                                      (15)
```

and the transformed density converges pointwise almost everywhere to
`1_(0,1)`. The required transition estimate, exact pushforward density, and
Scheffe step are now supplied by equations (L)--(Q) of
`R2_BETA_LOG_TAIL_PROOF_REPAIR_20260914.md`; hence (7) and (8) are established
for this exact family.

## Consequences and scope boundary

The naive statement that `q=o(x^2)` merely preserves the old critical
`epsilon sqrt(log(1/epsilon))` law is false.  This one-parameter family has
three distinct outcomes at the same quadratic coefficient `beta=1/2`:

| tail exponent | evidence scale | limiting `X` geometry |
| --- | --- | --- |
| `alpha>1/2` | `epsilon` | fixed heavy-tailed law |
| `alpha=1/2` | `epsilon log log(1/epsilon)` | logarithmically spread escape |
| `alpha<1/2` | `epsilon [log(1/epsilon)]^(1/2-alpha)` | algebraically spread escape |

This evidence is limited to the literal Gaussian product model and an even
coefficient.  It does not prove a general noncompact coarea/disintegration
result, a general posterior theorem, or any originality claim.
