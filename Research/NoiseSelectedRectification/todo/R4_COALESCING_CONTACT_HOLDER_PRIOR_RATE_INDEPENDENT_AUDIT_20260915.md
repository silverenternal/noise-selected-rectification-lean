# Independent audit: R4 Holder-prior compact rate

Status: **passed for the displayed scalar analytic atom; not integrated;
`priority_unverified`.**

This audit independently checks
`R4_COALESCING_CONTACT_HOLDER_PRIOR_RATE_EVIDENCE_20260915.md` against the
literal compact-transition proof in `manuscript/r4_coalescing_contact/main.tex`.
It assesses neither novelty nor journal fit.

## Hypotheses and scope

Let `m,n>=1`, `p=m+n`, `delta=epsilon^(1/p)`, and let `K` be compact.  The
audited statement assumes a bounded, nonnegative `rho` with `rho(0)>0` and a
**global** Holder estimate

```text
abs(rho(x)-rho(z)) <= A_alpha abs(x-z)^alpha
```

for one `0<alpha<=1`.  It makes no assertion from local Holder regularity,
mere continuity, noncompact `lambda`, or a parameter-dependent prior.  The
ambient theorem already uses the same bounded-continuous scalar-prior scope,
and its evidence integral is finite because the kernel has polynomial-
exponential tails; no probability-density normalization of `rho` is used.

## Envelope and evidence check

Choose `L>=1` with `K subset [-L,L]`.  If `abs(y)>=2L` and `lambda in K`,
then `abs(y-lambda)>=abs(y)/2`, so

```text
h_lambda(y) <= exp(-abs(y)^(2m+2n)/(2*2^(2n)))
             = exp(-2^(-2n-1) abs(y)^(2p)).
```

On the remaining compact interval `h_lambda<=1`.  Thus the stated `g_L`
dominates `h_lambda`; its `alpha`-moment is finite because the compact part
is finite and the tail is a polynomial times `exp(-c abs(y)^(2p))`.
Global Holder continuity then gives pointwise

```text
abs(rho(delta y)-rho(0)) h_lambda(y)
 <= A_alpha delta^alpha abs(y)^alpha g_L(y).
```

Integration gives the stated uniform `D<=A_alpha M_(alpha,K)delta^alpha`,
and the exact change of variables gives H1 with the displayed constant.

## Normalizer and TV check

For `abs(y)<=1` and `lambda in [-L,L]`, the exponent in `h_lambda` is at
most `(1+L)^(2n)/2`; integration gives
`H(lambda)>=b_K=2 exp(-(1+L)^(2n)/2)`.  With
`F=rho(delta .)h_lambda`, `G=rho(0)h_lambda`, `a=integral F`, and
`c=integral G`, the preceding bound gives `a>=c-D`.  The stated smallness
condition therefore yields the *actual* normalizer floor
`a>=rho(0)b_K/2`.

For nonnegative integrable functions,

```text
||F/a-G/c||_1 <= 2||F-G||_1/a.
```

Since total variation is half this `L1` distance,
`d_TV(F/a,G/c)<=D/a`, and substitution of the floor gives exactly H2:

```text
d_TV(P_(epsilon,lambda),Pi_lambda)
 <= 2 A_alpha M_(alpha,K) delta^alpha/(rho(0)b_K).
```

There is no missing factor of two and no replacement of `a` by the target
normalizer `c`.

## Continuity-only boundary and source scope

The first draft of the logarithmic counterexample said only to extend the
local formula nonnegatively.  That did not by itself make the *full*
evidence error nonnegative.  The evidence record now fixes a nonnegative
cutoff, supported where its logarithm is positive, with
`rho-rho(0)>=0` globally.  On `1<=abs(y)<=2` and
`delta<=e^(-2)/2`, it yields the explicit lower bound printed there; the
fixed integral of `h_0` is positive.  This validly excludes a universal
power rate under continuity alone.

The cited Bras (2022) record concerns fixed one- or finite-well degenerate
Gibbs scaling and weak rescaled limits.  Its checked theorem pages do not
provide the moving collision, compact-parameter TV statement, or Holder
amplitude estimate here.  That is a bounded theorem-scope comparison only,
not a novelty conclusion.

## Disposition

The scalar Holder-rate atom is mathematically sound after the explicit
counterexample repair.  It may support a later manuscript revision only with
a separate source, integration, and reproducibility audit.  It does not
alter R4's direct-comparator, Q2, originality, or submission gates; R4
remains `priority_unverified`.
