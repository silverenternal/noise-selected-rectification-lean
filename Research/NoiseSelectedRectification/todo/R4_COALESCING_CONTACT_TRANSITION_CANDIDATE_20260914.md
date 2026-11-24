# R4 coalescing-contact transition candidate

Status: `candidate / analytic blueprint / priority unverified`.

This note replaces neither the checked fixed two-contact example nor the
retired finite-contact paper lead.  It isolates a genuinely stronger question:
the **uniform double-scaling law while two contacts merge**.  It must not be
called novel, first, or submission-ready until the primary-source gate below
has been passed.

## Exact model and critical scale

Let `m,n >= 1`, let `rho : R -> [0,infty)` be a bounded continuous density
with `rho(0)>0` (the standard Gaussian density is the intended project
instance), and put

```text
r_tau(x) = x^m (x-tau)^n,
E_{eps,tau}(A) = integral_A rho(x)
  exp(-r_tau(x)^2/(2 eps^2)) dx.
```

For `delta_eps = eps^(1/(m+n))`, the substitution `x = delta_eps y` and
`tau = delta_eps lambda` gives the exact identity

```text
E_{eps, delta_eps lambda}(R)
 = delta_eps integral_R rho(delta_eps y)
     exp(-y^(2m) (y-lambda)^(2n)/2) dy.                 (1)
```

Thus `tau ~ eps^(1/(m+n))` is forced by the residual itself.  It is the only
scale at which neither the fused order `m+n` contact nor the two separated
contacts can be discarded.  In the project seed `m=2,n=4`, this is
`tau ~ eps^(1/6)`.

Define the canonical positive transition profile

```text
H_{m,n}(lambda) = integral_R exp(-y^(2m)(y-lambda)^(2n)/2) dy.
```

and let `Pi_lambda` be the probability law with this density divided by
`H_{m,n}(lambda)`.

## Candidate theorem: compact transition law

For every compact `Lambda subset R`, uniformly for `lambda in Lambda`,

```text
E_{eps,delta_eps lambda}(R) / delta_eps
     -> rho(0) H_{m,n}(lambda).                          (T1)
```

Moreover, if `X_{eps,lambda}` has normalized density proportional to the
integrand defining `E_{eps,delta_eps lambda}`, then uniformly for
`lambda in Lambda`,

```text
Law(X_{eps,lambda}/delta_eps) -> Pi_lambda                (T2)
```

in total variation.  Equivalently, for every bounded measurable `f`,

```text
E[f(X_{eps,lambda}/delta_eps)]
 -> integral f(y) dPi_lambda(y)
```

uniformly on compact `Lambda`.  The claim is deliberately formulated for the
actual residual and normalized evidence, not merely a normal-form integral.

For a Gaussian prior, local Lipschitz continuity of `rho` gives the expected
compact-`lambda` remainder `O(delta_eps)` in (T1), after an elementary
uniform-integrability estimate.  A general continuous prior gives the
corresponding modulus-of-continuity remainder.  These rates are proposed
proof targets and are not Lean-checked results yet.

## Matching theorem at the separated end

Write

```text
C_k = integral_R exp(-abs(u)^(2k)/2) du.
```

The canonical profile has the large-positive-parameter matching law

```text
H_{m,n}(lambda)
 = C_m lambda^(-n/m) + C_n lambda^(-m/n)
   + o(lambda^(-n/m) + lambda^(-m/n))                    (M1)
```

as `lambda -> +infty`.  Hence for paths `tau_eps -> 0` with
`lambda_eps = tau_eps/delta_eps -> +infty`, the proposed uniform separated
expansion is

```text
E_{eps,tau_eps}(R)
 = rho(0) C_m eps^(1/m) tau_eps^(-n/m)
 + rho(tau_eps) C_n eps^(1/n) tau_eps^(-m/n)
 + o(the displayed two positive terms).                  (T3)
```

The `rho(tau_eps)` form is retained because it is the correct local value at
the second root before the coalescing limit is taken.  For `m<n`, the second
term dominates; for `m>n`, the first dominates; and for `m=n` both remain.
For the project model `(m,n)=(2,4)`, (T3) reads

```text
E_{eps,tau} ~ rho(tau) C_4 eps^(1/4) tau^(-1/2)
```

in the separated-coalescing regime `tau/eps^(1/6) -> infinity`.  At the
opposite boundary `lambda -> 0`, `H_{m,n}(lambda) -> C_{m+n}`, recovering the
single fused order-`m+n` contact.  Together, (T1), (M1), and this boundary
limit give a checkable three-regime phase diagram:

| Regime | Scale | limiting location law / evidence |
| --- | --- | --- |
| `tau/delta_eps -> 0` | `delta_eps` | fused profile proportional to `exp(-abs(y)^(2(m+n))/2)` |
| `tau/delta_eps -> lambda in (0,infty)` | `delta_eps` | nontrivial `Pi_lambda` |
| `tau/delta_eps -> infinity` | two local widths | two-term law (T3), with the higher contact order selected |

This statement would be strictly stronger than the existing fixed
`x^2(x-1)^4` result because it resolves the crossover where the fixed-cutoff
three-region proof has no uniform separation.

## Conventional proof DAG

1. Prove a parameter-uniform integrable envelope for
   `exp(-y^(2m)(y-lambda)^(2n)/2)` on every compact lambda interval.  Outside
   a fixed ball containing `0` and `Lambda`, the polynomial is bounded below
   by a positive multiple of `abs(y)^(m+n)`.
2. Apply (1), uniform continuity of `rho` near zero, and the envelope to
   prove uniform `L1` convergence of the unnormalized scaled densities.
   Positivity and compact-uniform lower bounds for `H_{m,n}` turn this into
   total-variation convergence of normalized densities, proving (T1)--(T2).
3. For (M1), partition the `y` line into disjoint neighborhoods of `0` and
   `lambda`, plus an exterior region.  Set `u=lambda^(n/m)y` at zero and
   `v=lambda^(m/n)(y-lambda)` at lambda.  Dominated convergence gives the two
   constants; the exterior has a polynomial energy gap after choosing the
   neighborhoods at a fixed fraction of `lambda`.
4. Repeat the partition before the critical substitution, with neighborhoods
   of widths `eps^(1/m) tau^(-n/m)` and
   `eps^(1/n) tau^(-m/n)`, to make the error in (T3) uniform for every path
   `tau/delta_eps -> infinity`.
5. Only after the conventional proof is complete, formalize reusable exact
   scaling, positivity, and ratio atoms.  A Lean proof of (T1)--(T3) is not a
   prerequisite for stating their conventional proof, but every cited Lean
   fact must remain separately audited.

## Current analytic completion

`R4_COALESCING_CONTACT_ANALYTIC_EVIDENCE_20260914.md` now gives complete
conventional proofs of T1, T2, and M1 under the bounded-continuous prior
hypotheses above; with a globally Lipschitz prior, T1 and T2 have the stated
compact-parameter `O(delta_eps)` rate.  It also checks the two matching
constants and scales for `(m,n)=(2,4)`.

T3 is now proved separately in
`R4_COALESCING_CONTACT_T3_EVIDENCE_20260914.md`. Its simultaneous
`(epsilon,tau)` moving-domain argument is independent of the T1/T2/M1
compact-window proof, so the latter record remains a scoped analytic-core
audit rather than a proof of T3 by implication. The fused boundary is also
quantified in `R4_COALESCING_CONTACT_FUSED_BOUNDARY_EVIDENCE_20260914.md`.
These completed scalar atoms do not change the primary-source status: the
full package remains `priority unverified`.

## Falsification boundaries

* Fixed `tau>0` is ordinary separated degenerate Laplace asymptotics; it does
  not test this candidate.
* A pointwise result for one fixed `lambda` is insufficient.  The theorem
  needs compact-uniform convergence and the `lambda -> infinity` matching.
* The profile alone is not enough: it must be connected to the original
  residual and normalized location law through (1).
* If `rho(0)=0`, has a singularity, or changes with `eps`, the stated leading
  law can fail or have a different power.  Such priors require a separate
  theorem.
* If roots merge at a different algebraic normal form, or if additional zeros
  enter the `delta_eps` window, `H_{m,n}` is the wrong canonical profile.
* This scalar family does not establish NSR-S, noncompact `G_q` control,
  general coarea/disintegration, or an arbitrary multidimensional singular
  geometry.

## Initial primary-source gate

The following direct metadata search was run on 2026-09-14:

```sh
curl -L -G https://api.crossref.org/works \
  --data-urlencode 'query=coalescing minima Laplace integral uniform asymptotic' \
  --data-urlencode 'rows=20'
```

It returned, among others:

| Source | Locator recovered | What it implies now |
| --- | --- | --- |
| N. M. Temme, *Uniform asymptotic expansions of Laplace integrals*, **Analysis** 3 (1983), DOI `10.1524/anly.1983.3.14.221` | title, author, year, DOI from Crossref metadata | Directly relevant uniform-Laplace precedent. The theorem text and hypotheses have not been recovered, so it neither proves nor rules out (T1)--(T3) in this audit. |
| N. M. Temme, *Laplace type integrals: transformation to standard form and uniform asymptotic expansions*, **Quart. Appl. Math.** (1985), DOI `10.1090/qam/782260` | title and DOI from Crossref metadata | A second direct standard-form/uniformity comparator; no theorem page inspected. |
| R. Bleistein, *Uniform Asymptotic Expansions of Integrals with Many Nearby Stationary Points and Algebraic Singularities*, **Indiana Univ. Math. J.** (1967), DOI `10.1512/iumj.1968.17.17033` | title and DOI from Crossref metadata | Relevant broad coalescence tradition, but apparently oriented to stationary-phase/singularity settings; exact applicability unverified. |

The DOI landing request for Temme (1983) returned HTTP `202` with zero body,
and a direct Crossref DOI record request returned HTTP `429` on this date.
Neither is primary theorem text.  Therefore this search **fails the priority
gate by incompleteness**: it is evidence of serious prior art, not evidence
of absence or of novelty.  Before any manuscript calls this a contribution,
retrieve and inspect theorem statements/pages from Temme (1983, 1985), then
search degenerate-minimum and Bayesian/small-noise selection literature for
the exact normalized-law conclusion.

## Decision rule

The candidate is worth proving as an atomic mathematical result because it
has an exact scaling identity and a complete finite-dimensional proof route.
It is not currently eligible for the requested high-originality Q2 lead.
It becomes eligible only if primary theorem comparison shows that no source
subsumes the joint package: algebraic coalescence, compact-uniform total
variation transition, separated-end matching, and normalized selection for
the actual squared residual.  If Temme-style normal-form theory already
covers that package, retain the result as a formally verified case study and
retire it as a novelty lead.
