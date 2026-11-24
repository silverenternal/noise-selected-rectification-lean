# Independent audit: R4 noncompact-lambda relative moment

Date: 2026-09-15

Status: **passed for the stated scalar analytic atom; not integrated;
`priority_unverified`.**

This is an independent check of
`R4_NONCOMPACT_LAMBDA_RELATIVE_MOMENT_EVIDENCE_20260915.md` and of the
proposed lemma `(MR)` in `R4_NEXT_ADMISSIBLE_PROOF_ATOM_20260915.md`.  It
checks the literal kernel, both signs of the moving parameter, all positive
integer contact orders, the actual-normalizer step, and the claimed
coalescing-path consequence.  It makes no claim about a general normal form,
priority, novelty, journal fit, or submission readiness.

## Audited statement and scope

For positive integers `m,n`, put `p=m+n` and

```text
h_lambda(y) = exp(-y^(2m)(y-lambda)^(2n)/2),
H(lambda)   = integral_R h_lambda(y) dy,
M_alpha(lambda) = integral_R |y|^alpha h_lambda(y) dy.
```

For every `0<alpha<=1`, the audited claim is that a finite
`B_(m,n,alpha)` exists with

```text
M_alpha(lambda) <= B_(m,n,alpha)(1+|lambda|)^alpha H(lambda)       (MR)
```

for every real `lambda`.  The consequences additionally require a bounded,
nonnegative prior with `rho(0)>0` and a **global** alpha-Holder estimate.
They do not follow from continuity at zero or from local Holder regularity.

## Independent proof of (MR)

Simultaneous reflection is exact, without exchanging the two contact orders:

```text
h_(-lambda)(-y) = h_lambda(y).
```

It follows by substitution that both `H` and `M_alpha` are even functions of
`lambda`; it therefore suffices to consider `lambda=L>=0`.

For `0<=L<=2`, if `|y|>=4`, then `|y-L|>=|y|/2`, whence

```text
h_L(y) <= exp(-2^(-2n-1)|y|^(2p)).
```

Together with the bound one on `|y|<4`, this gives an integrable common
envelope and a finite alpha-moment.  On `|y|<=1`,
`|y-L|<=3` and `|y|^(2m)<=1`, hence

```text
H(L) >= 2 exp(-3^(2n)/2) > 0.
```

Thus `(MR)` holds on this compact parameter range.

Now let `L>=2`.  On the interval

```text
y = L^(-n/m) u,     |u|<=1,
```

we have `|y|<=1`, `|y-L|<=L+1<=3L/2`, and therefore

```text
y^(2m)|y-L|^(2n) <= (3/2)^(2n).
```

Its length is `2 L^(-n/m)`, proving the order-sensitive lower bound

```text
H(L) >= 2 exp(-(3/2)^(2n)/2) L^(-n/m).                    (1)
```

The exponent is correctly tied to the contact at zero.  No symmetric
replacement was used.  A lower bound from the other zero is unnecessary;
when that contribution is larger it can only increase `H(L)`.

On `|y|<=2L`, direct comparison gives

```text
integral_{|y|<=2L} |y|^alpha h_L(y) dy <= (2L)^alpha H(L). (2)
```

For `y>2L`, `|y-L|>=|y|/2`; for `y<-2L`,
`|y-L|>=|y|`.  Consequently on both tails

```text
h_L(y) <= exp(-c_n |y|^(2p)),   c_n=2^(-2n-1).             (3)
```

Let `K=sup_{r>=0} r^alpha exp(-c_n r^(2p)/2)<infinity`.
Since `p>=2` and `r>=2L>=4`, the tail contribution `Q(L)` obeys

```text
Q(L) <= 2K integral_(2L)^infinity exp(-c_n r^(2p)/2) dr
      <= (4K/c_n) exp(-c_n L).                              (4)
```

The final inequality follows from `r^(2p)/2>=r/2` and direct integration
of `exp(-c_n r/2)`.  Dividing (4) by (1) yields a constant times

```text
L^(n/m) exp(-c_n L),
```

which is bounded by a constant times `L^alpha` because
`L^(n/m-alpha) exp(-c_n L)` is bounded on `[2,infinity)`.  Combining this
with (2) proves `(MR)` for `L>=2`, and reflection proves it for every real
`lambda`.

## Contact-order and sign checks

The lower-bound and tail calculation applies for every positive integer
pair.  In the three required concrete cases, its order dependence is:

| `(m,n)` | lower bound supplied by the zero at `0` | residual factor after division by `L^alpha` |
| --- | --- | --- |
| `(1,1)` | constant times `L^(-1)` | `L^(1-alpha) exp(-cL)` |
| `(2,4)` | constant times `L^(-2)` | `L^(2-alpha) exp(-cL)` |
| `(4,2)` | constant times `L^(-1/2)` | `L^(1/2-alpha) exp(-cL)` |

Every displayed residual factor is bounded for `L>=2`, including at
`alpha=1` and as `alpha` tends to zero from above.  The negative-parameter
case is not inferred from a false exchange of `m` and `n`: it is exactly the
change of variables `y -> -y` in `h_(-L)`, as above.

## Relative evidence and TV check

For `delta=epsilon^(1/p)` and `tau=delta lambda`, exact rescaling gives

```text
E_(epsilon,delta lambda)(R)
 = delta integral_R rho(delta y) h_lambda(y) dy.
```

Put `F=rho(delta .)h_lambda`, `G=rho(0)h_lambda`,
`A=integral F`, `C=integral G=rho(0)H(lambda)`.  Global Holder continuity
and `(MR)` give

```text
D := ||F-G||_1
 <= A_alpha delta^alpha M_alpha(lambda)
 <= theta C,
theta = A_alpha B_(m,n,alpha) delta^alpha(1+|lambda|)^alpha/rho(0).
```

The absolute relative-evidence bound follows from `|A-C|<=D`.  When
`theta<1`, the required denominator is the actual normalizer:

```text
A >= C-D >= (1-theta)C.
```

For nonnegative integrable functions,

```text
||F/A-G/C||_1 <= 2D/A.
```

Under the convention `d_TV=||.||_1/2`, this gives exactly

```text
d_TV(F/A,G/C) <= theta/(1-theta).
```

There is no missing factor of two and no substitution of the target
normalizer for the actual one.

## Path and boundary check

Along every path `epsilon -> 0`, `tau -> 0`, with
`lambda=tau/delta`,

```text
delta^alpha(1+|lambda|)^alpha = (delta+|tau|)^alpha -> 0.
```

Hence `theta->0`, proving both stated relative evidence convergence and
canonical total-variation convergence, for positive and negative paths.

The restriction `tau->0` is essential.  For `m=n=1`, take the bounded
globally Lipschitz Gaussian prior and fixed `tau=1`.  Local changes of
variables at the two equal-order zeroes show that the actual rescaled law
assigns asymptotic mass

```text
rho(0)/(rho(0)+rho(1))
```

to `(-infinity,lambda/2)`, whereas the canonical kernel has equal limiting
contact masses and assigns `1/2`.  Since `rho(1) != rho(0)`, their TV
distance cannot tend to zero.  Thus the record does not improperly extend
the result to fixed nonzero separation.

## Disposition

The proposed relative-moment lemma and its relative evidence/TV consequence
are mathematically valid at the stated scalar, globally Holder scope.  The
atom is now independently audited but has not been integrated into the R4
manuscript.  It does not change the R4 direct-source, priority, Q2, or
submission status.
