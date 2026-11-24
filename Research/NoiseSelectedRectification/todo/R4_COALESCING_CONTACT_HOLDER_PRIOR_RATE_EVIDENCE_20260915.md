# R4 coalescing-contact: Holder-prior quantitative rate

Status: **proved and independently audited (scalar analytic atom);
`priority_unverified`.**

This record strengthens only the prior-regularity/rate clause in the compact
R4 transition.  It is not a manuscript change, does not alter the kernel or
the parameter regime, and supplies no novelty or publication claim.

## Finite target and falsification boundary

Fix integers `m,n >= 1`, put `p=m+n`, `delta=epsilon^(1/p)`, and retain

```text
h_lambda(y) = exp(-y^(2m)(y-lambda)^(2n)/2),
E_(epsilon,delta lambda)(R)
 = delta integral_R rho(delta y) h_lambda(y) dy.
```

Let `K` be compact and choose `L>=1` with `K subset [-L,L]`.  The existing
compact-transition proof has the common integrable envelope

```text
g_L(y) = 1_{abs(y)<2L} + exp(-2^(-2n-1) abs(y)^(2p)).
```

Suppose, in addition to R4's bounded, nonnegative prior assumptions, that
there are `alpha in (0,1]` and `A_alpha < infinity` such that

```text
abs(rho(x)-rho(z)) <= A_alpha abs(x-z)^alpha       for all x,z in R.  (H)
```

Define

```text
M_(alpha,K) = integral_R abs(y)^alpha g_L(y) dy < infinity,
b_K = 2 exp(-(1+L)^(2n)/2).
```

Then, for every `lambda in K`,

```text
abs(E_(epsilon,delta lambda)(R)/delta-rho(0)H(lambda))
 <= A_alpha M_(alpha,K) delta^alpha.                         (H1)
```

When `A_alpha M_(alpha,K) delta^alpha <= rho(0)b_K/2`, the law
`P_(epsilon,lambda)` of `X/delta` satisfies

```text
d_TV(P_(epsilon,lambda), Pi_lambda)
 <= 2 A_alpha M_(alpha,K) delta^alpha/(rho(0)b_K).            (H2)
```

Thus both compact-window conclusions have rate `O_K(delta^alpha)`.  At
`alpha=1` this recovers the existing globally Lipschitz rate.  This is a
strictly broader regularity formulation for the project: for example a
bounded global `alpha`-Holder prior with `0<alpha<1` need not be Lipschitz.

The proposed extension was first checked against the tempting stronger claim
that bounded continuity at zero alone implies a universal power rate.  That
claim is false.  Choose a bounded continuous cutoff `psi:R->[0,1]` that is
one on `abs(x)<=e^(-2)`, supported in `abs(x)<e^(-1)`, and nonnegative
everywhere, and set, for `x != 0`,

```text
rho(x) = rho(0) + psi(x)/log(e/abs(x)),
```

with `rho(0)` at zero.  This is bounded, continuous, nonnegative, and
`rho-rho(0)>=0` globally.  For `delta<=e^(-2)/2`, `psi(delta y)=1` on
`1<=abs(y)<=2`; hence, at `lambda=0`,

```text
E_(epsilon,0)(R)/delta-rho(0)H(0)
 >= (integral_(1<=abs(y)<=2) h_0(y) dy)/log(e/delta).
```

The fixed numerator is positive.  Since `1/log(e/delta)` is not
`O(delta^beta)` for any `beta>0`, no unspecified-continuity power-rate
statement may replace (H).

## Conventional proof

The envelope already gives `h_lambda <= g_L` for all `lambda in K`.  By (H),

```text
abs(rho(delta y)-rho(0)) h_lambda(y)
 <= A_alpha delta^alpha abs(y)^alpha g_L(y).
```

Integrating proves

```text
D := ||rho(delta .)h_lambda-rho(0)h_lambda||_1
 <= A_alpha M_(alpha,K) delta^alpha.                         (1)
```

The exact scaled evidence identity and (1) prove (H1).  The existing lower
bound `H(lambda)>=b_K` gives, with

```text
F = rho(delta .)h_lambda,  G = rho(0)h_lambda,
a = integral F,        c = integral G,
```

the estimates `c >= rho(0)b_K` and `a >= c-D`.  Under the displayed smallness
condition, `a >= rho(0)b_K/2`.  For nonnegative integrable functions,

```text
d_TV(F/a,G/c) <= ||F-G||_1/a.
```

Indeed, its left side is one half of the `L1` distance and
`||F/a-G/c||_1 <= 2||F-G||_1/a`.  Combining this with (1) proves (H2).
No differentiability of `rho` is used.

## Closest checked comparator and scope

The closest recovered normalized degenerate-Gibbs comparator remains Bras
(2022), Theorems 3--6, read in
`R4_BRAS_2022_FIXED_DEGENERATE_GIBBS_COMPARATOR_20260915.md`.  Its checked
fixed-well/finite-fixed-well statements use their own smooth local energy
structure and yield weak rescaled conclusions; they do not state this moving
collision family, compact-parameter TV result, or the elementary global
Holder-amplitude rate (H1)--(H2).  This is a theorem-scope comparison only;
it is neither an exhaustive search nor evidence of novelty.

## Independent-scope audit plan

An auditor who did not write this record should check the following before
any manuscript integration:

1. Re-derive the `g_L` tail coefficient from `abs(y-lambda)>=abs(y)/2` for
   `abs(y)>=2L`, and verify `M_(alpha,K)<infinity` for every `alpha>0`.
2. Check that the denominator used in the normalization inequality is the
   actual normalizer `a`, and that its lower bound follows from `a>=c-D`.
3. Verify the convention `d_TV=||.||_1/2`, including the factor two in (H2).
4. Verify the logarithmic-modulus counterexample by restricting to a fixed
   compact `y` interval on which `h_0` has positive integral.
5. Confirm that no claim has been made for local Holder regularity alone,
   arbitrary continuous priors, noncompact `lambda`, a new literature
   priority, or manuscript readiness.

## Disposition

The finite target is valid at the stated scalar scope and has passed the
separate independent audit
`R4_COALESCING_CONTACT_HOLDER_PRIOR_RATE_INDEPENDENT_AUDIT_20260915.md`.
It is suitable only as an optional, narrowly scoped regularity clarification.
R4 remains `priority_unverified`.
