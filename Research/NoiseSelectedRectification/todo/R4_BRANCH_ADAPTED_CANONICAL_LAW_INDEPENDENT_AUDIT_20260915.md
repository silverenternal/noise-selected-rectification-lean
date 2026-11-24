# Independent audit: R4 branch-adapted canonical law

Date: 2026-09-15

Status: **passed for the stated literal scalar analytic atom; not integrated;
`priority_unverified`.**

This independently checks
`R4_BRANCH_ADAPTED_CANONICAL_LAW_EVIDENCE_20260915.md`.  It checks the
contact-relative moment estimate, exact rescaling, normalization floor, and
the total-variation factor.  It also checks compatibility with the current
R4 manuscript.  It establishes no normal-form, multidimensional, priority,
novelty, journal, or submission conclusion.

## Audited scope

For positive integers `m,n`, put `p=m+n`,

```text
h_lambda(y) = exp(-y^(2m)(y-lambda)^(2n)/2),
H(lambda)   = integral_R h_lambda(y) dy,
d_lambda(y) = min(|y|,|y-lambda|).
```

The audited statement assumes a bounded nonnegative globally
`alpha`-Holder prior `rho`, with `rho(0)>0` and `0<alpha<=1`.  For
`tau=delta lambda`, `delta=epsilon^(1/p)`, it uses the measurable
nearest-contact weight

```text
q_(tau,lambda)(y) = rho(0)     if |y| <= |y-lambda|,
                    rho(tau)   otherwise.
```

It claims a finite `D_(m,n,alpha)` with

```text
integral d_lambda(y)^alpha h_lambda(y) dy <= D H(lambda)    (CM)
```

uniformly in real `lambda`, and then an `O(delta^alpha)` relative evidence
and TV comparison with the normalized `q h_lambda` law for
`|tau|<=r_star`.  The target law is deliberately branch-adapted; it is not
the manuscript's single-weight `Pi_lambda`.

## Independent check of (CM)

Simultaneous reflection is exact:

```text
h_(-lambda)(-y)=h_lambda(y),
d_(-lambda)(-y)=d_lambda(y).
```

Thus it suffices to take `lambda=L>=0`.

For `0<=L<=2`, the stated envelope

```text
g(y) = 1_{|y|<4} + exp(-2^(-2n-1)|y|^(2p))
```

dominates `h_L`: for `|y|>=4`, `|y-L|>=|y|/2`, so the exponent is at least
`2^(-2n-1)|y|^(2p)`.  Since `d_L<=|y|`, its alpha moment against `g` is
finite.  The positive compact lower bound for `H(L)` already used in the
manuscript then supplies a finite relative constant on this range.

For `L>=2`, split at `L/2`.  On `y<=L/2`, `d_L(y)<=|y|` and
`|y-L|>=L/2`; hence

```text
integral_(y<=L/2) d_L(y)^alpha h_L(y) dy
 <= L^(-n(alpha+1)/m)
    integral_R |u|^alpha exp(-2^(-2n-1)|u|^(2m)) du.
```

The power comes from `u=L^(n/m)y`, including its Jacobian.  The symmetric
calculation on `y>=L/2`, after `t=y-L`, gives exactly
`L^(-m(alpha+1)/n)` with the contact orders interchanged.  Neither half-line
omits a region and their overlap at the midpoint has measure zero.

The two intervals centered at the roots, of radii `L^(-n/m)` and
`L^(-m/n)`, are disjoint for `L>=2`: both radii are strictly below one, so
their sum is strictly below the centre separation.  On the first interval,
`|y-L|<L+1<=3L/2`; on the second, `|y|<L+1<=3L/2`.
Consequently the two lower contributions to `H(L)` are respectively

```text
2 exp(-(3/2)^(2n)/2)L^(-n/m),
2 exp(-(3/2)^(2m)/2)L^(-m/n).
```

Dividing each half-line estimate by its matching lower contribution leaves
`L^(-n alpha/m)` and `L^(-m alpha/n)`, each at most one.  This proves (CM)
with the displayed finite maximum constant.  The proof correctly preserves
the distinct contact orders `m,n`.

## Normalizer and TV check

The rescaling is exact:

```text
E_(epsilon,tau)(R)/delta = integral rho(delta y)h_lambda(y) dy.
```

The selected contact `c(y)` is `0` or `tau` and satisfies
`|delta y-c(y)|=delta d_lambda(y)`, including at the tie under the declared
convention.  Holder continuity and (CM) therefore give

```text
||rho(delta .)h_lambda-q h_lambda||_1
 <= A_alpha D delta^alpha H(lambda).                         (1)
```

For `|tau|<=r_star=(rho(0)/(2A_alpha))^(1/alpha)` when `A_alpha>0`, Holder
continuity gives `rho(tau)>=rho(0)/2`.  Both values of `q` are then at least
`rho(0)/2`, so its normalizer `C` obeys `C>=rho(0)H(lambda)/2`.
Thus (1) is at most

```text
eta_epsilon C,
eta_epsilon = 2 A_alpha D delta^alpha/rho(0).
```

The factor two is required by this denominator floor and is correct.  If
`A` is the actual scaled normalizer, then `A>=C-||F-G||_1>=
(1-eta_epsilon)C`.  For nonnegative densities,

```text
d_TV(F/A,G/C) <= ||F-G||_1/A,
```

because the corresponding L1 inequality has factor two and
`d_TV=L1/2`.  Hence the audited bound is exactly
`eta_epsilon/(1-eta_epsilon)`, with no missing factor.

## Manuscript compatibility

The existing global theorem in `manuscript/r4_coalescing_contact/main.tex`,
Theorem `thm:global-canonical-law`, compares to `Pi_lambda`, whose amplitude
is `rho(0)` at both roots.  Its stated every-path conclusion therefore
requires `tau->0`; the following `Necessary coalescence condition` remark
explicitly records why fixed nonzero `tau` can fail.

The audited atom instead defines its target using `rho(tau)` near the second
root.  It therefore has no logical conflict with that remark and correctly
permits fixed sufficiently small nonzero `tau` within `|tau|<=r_star`.
If integrated, its theorem must define the normalized branch-adapted law
explicitly, retain the `|tau|<=r_star` condition, and state that it is a new
target law rather than a strengthened convergence claim for `Pi_lambda`.

## Audit decision

All requested midpoint, root-lower-bound, order-interchange, and
normalization-factor checks pass.  The evidence is suitable for a separate
scoped manuscript-integration decision and a subsequent post-integration
audit.  Its status remains `priority_unverified`.
