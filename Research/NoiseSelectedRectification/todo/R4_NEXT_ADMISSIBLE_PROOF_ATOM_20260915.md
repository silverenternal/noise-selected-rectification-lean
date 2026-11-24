# R4 next admissible proof atom: global moving-parameter canonical TV bound

Date: 2026-09-15

Status: **analytic proof evidence recorded; independently unverified; not
integrated; `priority_unverified`.**

The first proof node and its stated relative evidence/TV consequences are
now recorded in `R4_NONCOMPACT_LAMBDA_RELATIVE_MOMENT_EVIDENCE_20260915.md`.
This blueprint is not promoted further until an independent adversarial audit
checks that record.

## Why this atom is admissible now

This is the nearest unclosed analytic strengthening of the R4 fallback
manuscript.  The existing proof package has:

* compact-`lambda` evidence and total-variation convergence (`T1`, `T2`);
* a quantitative fused boundary for `lambda -> 0`;
* separated-contact evidence expansions for `abs(lambda) -> infinity` on
  both signs of `tau`; and
* a compact-window global-Holder rate.

It explicitly does **not** provide canonical-law total-variation control for
unbounded `lambda`; see
`R4_COALESCING_CONTACT_FUSED_BOUNDARY_POST_INTEGRATION_REPLAY_20260915.md`.
The atom below removes exactly that analytical gap under the already-used
global Holder hypothesis.  It is connected directly to the R4 manuscript and
is a finite proof task, rather than a new literature search or a broad normal
form claim.

Its predecessors are the exact scaling identity and normalization inequality
in `manuscript/r4_coalescing_contact/main.tex`, and the global-Holder compact
rate in `R4_COALESCING_CONTACT_HOLDER_PRIOR_RATE_EVIDENCE_20260915.md`.
The same-day artifact required by the active delivery standard is this finite
blueprint, including its theorem statement, proof DAG, falsification gates,
and retirement condition.

## Exact proposed theorem

Fix integers `m,n >= 1`, write `p=m+n`, and define

```text
h_lambda(y) = exp(-y^(2m) (y-lambda)^(2n) / 2),
H(lambda)   = integral_R h_lambda(y) dy,
delta       = epsilon^(1/p).
```

Let `rho : R -> [0,infinity)` be bounded, with `rho(0)>0`, and suppose that
for some `0 < alpha <= 1` and finite `A_alpha`,

```text
abs(rho(x)-rho(z)) <= A_alpha abs(x-z)^alpha
                                                        for all x,z in R.
```

Let `P_(epsilon,lambda)` be the law of `X/delta` under the normalized
evidence density

```text
rho(x) exp(-x^(2m)(x-delta*lambda)^(2n)/(2 epsilon^2)) dx,
```

and let `Pi_lambda` have density `h_lambda/H(lambda)`.  The proposed finite
lemma is

```text
There is B_(m,n,alpha) < infinity such that, for every lambda in R,

 integral_R abs(y)^alpha h_lambda(y) dy
 <= B_(m,n,alpha) (1+abs(lambda))^alpha H(lambda).       (MR)
```

Consequently, setting

```text
theta_(epsilon,lambda)
 = (A_alpha B_(m,n,alpha)/rho(0))
   delta^alpha (1+abs(lambda))^alpha,
```

the exact scaled evidence satisfies

```text
abs(E_(epsilon,delta*lambda)(R)/(delta*rho(0)*H(lambda)) - 1)
 <= theta_(epsilon,lambda),                               (Erel)
```

and, whenever `theta_(epsilon,lambda)<1`,

```text
d_TV(P_(epsilon,lambda), Pi_lambda)
 <= theta_(epsilon,lambda)/(1-theta_(epsilon,lambda)).    (TVrel)
```

In particular, for every path `epsilon -> 0` and `tau -> 0` of either sign,
with `lambda=tau/delta`,

```text
E_(epsilon,tau)(R)/(delta*rho(0)*H(lambda)) -> 1,
d_TV(P_(epsilon,lambda), Pi_lambda) -> 0.                 (GC)
```

Indeed, `delta*(1+abs(lambda)) = delta+abs(tau) -> 0`.

The assertion is deliberately only for the literal scalar polynomial kernel
and a globally Holder prior.  It is not a uniform expansion for fixed
nonzero `tau`, a general coalescence theorem, a multidimensional result, or a
priority claim.

## Proof DAG

```text
exact rescaling + global Holder
              |
              v
D(lambda) := ||rho(delta .) h_lambda-rho(0)h_lambda||_1
    <= A_alpha delta^alpha integral |y|^alpha h_lambda
              |
              +-----------------------+
              |                       |
              v                       v
        compact |lambda|<=2      large |lambda|>=2
        common envelope +         inner/outer split
        denominator floor          + root-zero lower bound
              |                       |
              +-----------(MR)-------+
                          |
                          v
                  D/(rho(0)H) <= theta
                          |
              +-----------+-----------+
              |                       |
              v                       v
        relative evidence       actual-normalizer floor
                                  + L1 normalization inequality
              |                       |
              +-----------(Erel, TVrel)+
                          |
                          v
                 delta(1+|lambda|)->0 gives (GC)
```

The only new analytic node is `(MR)`.  For `L=abs(lambda)>=2`, split the
moment integral at `abs(y)=2L`.  On the inner part,

```text
abs(y)^alpha <= (2L)^alpha.
```

On the outer part, the polynomial kernel has an integrable
`exp(-c abs(y)^(2p))` tail.  A lower bound for `H(lambda)` comes from the
root-zero interval `y=L^(-n/m)u`, `abs(u)<=1`; it gives
`H(lambda) >= c_(m,n) L^(-n/m)`.  Dividing the exponentially small outer
tail by that lower bound is bounded by a constant times `L^alpha`.  For
`L<=2`, the existing compact envelope and lower normalizer bound prove (MR).
Reflection `(y,lambda) -> (-y,-lambda)` reduces the large-parameter proof to
`lambda>=2` without interchanging `m,n`.

## Finite falsification checks before proof promotion

1. **Kernel-moment check.** Derive both sides of (MR) separately for
   `m=n=1`, `m=2,n=4`, and `m=4,n=2`.  The proof must retain the lower-bound
   exponent `L^(-n/m)` associated with the zero contact; replacing it by an
   unverified symmetric power is a failure.
2. **Outer-tail check.** Verify the tail bound on both half-lines.  For
   `y<-2L`, use `abs(y-lambda)>=abs(y)`, while for `y>2L`, use
   `abs(y-lambda)>=abs(y)/2`.  A one-sided bound cannot justify (MR).
3. **Normalization check.** From `D <= theta*rho(0)H`, prove that the
   *actual* normalizer is at least `(1-theta)rho(0)H`; do not normalize by
   the target normalizer alone.  With `d_TV=||.||_1/2`, the final factor is
   exactly `theta/(1-theta)`.
4. **Path boundary check.** For `m=n=1` and a nonconstant bounded Lipschitz
   prior, keep `tau=tau_0 != 0` fixed.  Then `lambda -> infinity` but the
   canonical target weights both contacts using `rho(0)`, whereas the actual
   second contact has weight `rho(tau_0)`.  This excludes extending (GC) to
   fixed nonzero `tau`.
5. **Regularity boundary check.** The existing logarithmic-modulus example
   in `R4_COALESCING_CONTACT_HOLDER_PRIOR_RATE_EVIDENCE_20260915.md` excludes
   replacing the Holder hypothesis by a universal power-rate assertion from
   continuity alone.  No such replacement is allowed here.

## Proof/review deliverables

1. Write a conventional proof record for `(MR)`, `(Erel)`, and `(TVrel)`
   with explicit finite constants or explicitly named finite constants whose
   integrability is proved.
2. Run an independent adversarial audit that checks the two tails, the root
   lower bound, the `lambda<0` reflection, and TV normalization factors.
3. Only after both records pass, integrate a scoped theorem into the R4
   manuscript, run a current-source double `pdflatex` replay, and repeat the
   independent post-integration audit.
4. Update the execution ledger only after one of those proof/audit states
   changes.  This blueprint itself changes no gate state.

## Retirement or narrowing condition

Retire this atom if `(MR)` is false for any positive integer pair `(m,n)` and
`0<alpha<=1`, or if the verified bound necessarily grows faster than
`(1+abs(lambda))^alpha` so that `delta(1+abs(lambda)) -> 0` does not imply
the stated convergence.  Narrow it to specified order pairs if the proof
requires an order relation between `m` and `n`.  Do not integrate it if the
only available proof assumes a fixed compact `lambda` set, since that is
already proved.

## Disposition

No manuscript or ledger status changes are justified by a blueprint.  R4
remains the `priority_unverified` fallback, and the active R7 lead is
unchanged.
