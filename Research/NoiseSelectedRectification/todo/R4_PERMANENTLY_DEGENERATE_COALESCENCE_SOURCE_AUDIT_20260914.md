# R4 permanently-degenerate coalescence: primary-source audit

Status: **`priority_unverified`; this audit does not support a novelty or
firstness claim.**  It supplements, rather than supersedes,
`R4_COALESCING_CONTACT_PRIMARY_PRIORITY_AUDIT_20260914.md`.  The question
here is deliberately narrower: whether primary asymptotics literature already
contains a theorem for real Laplace integrals having several *already
degenerate* contacts while their locations coalesce.

## Candidate tested

For positive integers `m,n`, a bounded continuous `rho` with `rho(0)>0`, and

```text
r_tau(x) = x^m (x-tau)^n,
E(eps,tau) = integral_R rho(x) exp(-r_tau(x)^2/(2 eps^2)) dx,
delta = eps^(1/(m+n)), lambda = tau/delta,
```

the features under test are exactly those already proved for this scalar model:

| Feature | Target |
| --- | --- |
| T1 | critical scaling `tau=delta lambda` and compact-`lambda` uniform evidence profile |
| T2 | compact-`lambda` total-variation convergence of the normalized scaled real laws |
| M1 | explicit two-root separated-end matching of that profile |
| T3 | an original-variable expansion on every path `tau/delta -> +infinity` |

For `m>1` or `n>1`, the two zeroes are permanently degenerate even when
`tau != 0`: the real phase `x^(2m)(x-tau)^(2n)/2` has stationary orders
`2m-1` and `2n-1` at them.  Its derivative also has an intervening critical
point, so a source for a single isolated saddle is not automatically a source
for this family.

## Recovered primary theorem-level source

### Bennett--Howls--Nemes--Olde Daalhuis (2018)

* T. Bennett, C. J. Howls, G. Nemes and A. B. Olde Daalhuis, *Globally Exact
  Asymptotics for Integrals with Arbitrary Order Saddles*, **SIAM J. Math.
  Anal.** 50 (2018), 2144--2177, DOI
  [`10.1137/17M1154217`](https://doi.org/10.1137/17M1154217).
* Primary publisher PDF recovered from the Kent Academic Repository:
  `https://kar.kent.ac.uk/68713/1/M115421.pdf` (HTTP 200 on 2026-09-14,
  `Content-Length: 5455134`, `Content-MD5: MRZmotpAkW4msORNn2grVA==`).
  The downloaded, 35-page PDF has SHA-256
  `4120efd9c2254d252c5fef408437f6bd0a82e528f8f70c648c398c8b57750064`.
* Checked pages: printed pp. 2147--2150, Section 2 and equations
  (1)--(12); pp. 2162--2163, Section 6 and (45); and p. 2144 abstract.

This is materially closer than the earlier simple-saddle comparators.  On
printed p. 2147 it defines a critical point of order `omega_j-1` by
`f^(p)(t^(j))=0` for `1 <= p < omega_j` and
`f^(omega_j)(t^(j)) != 0`; `omega_j>2` is explicitly called a degenerate
saddle.  It then studies (1), a complex steepest-descent contour integral

```text
I^(n)(z; alpha_n) = integral_(P^(n)) exp(-z f(t)) g(t) dt, |z| -> infinity.
```

The checked assumptions on pp. 2147--2149 are that `f` and `g` are analytic
in the closure of a steepest-descent domain, the relevant paths go to infinity,
the set of adjacent saddles is nonempty and finite, and initially each adjacent
contour contains one saddle.  Printed p. 2150, equations (9)--(12), gives the
asymptotic expansion about an order-`omega_n-1` saddle and an *exact remainder*
expressed as a sum over adjacent saddles of arbitrary orders.  The prose below
(12) identifies this as a main result and explicitly says those adjacent saddles
may be degenerate.  Thus this is a verified multi-saddle, arbitrary-degeneracy
primary theorem/result, not a title-only hit.

Its Section 6 is an additional checked boundary: pp. 2162--2163 treats a
Pearcey integral and states that two of three saddles coalesce on a cusp.  That
example concerns the caustic/degenerate configuration itself; the inspected pages
do not provide a theorem uniform in the distance to the caustic.

## Feature-by-feature inclusion decision

| R4 feature | What the recovered source provides | Inclusion decision |
| --- | --- | --- |
| Permanently degenerate, separated contacts | Its fixed analytic phase may have a finite set of isolated saddles of arbitrary finite orders; its exact remainder sums over adjacent degenerate saddles. | **Strong methodological and fixed-phase precedent.**  With an analytic amplitude and after separately verifying the contour hypotheses, it can address expansions around an R4 contact for a fixed `tau>0`. |
| T1 critical double scaling | The large parameter is `z` for a fixed analytic `f(t)`; pp. 2147--2150 contain no varying `tau`, no `tau=z^{-1/(2(m+n))} lambda`, and no compact-parameter evidence profile. | **Not directly included.**  The source's use of the word “coalesced” does not supply uniformity in the R4 separation parameter. |
| T2 normalized real probability laws in TV | The object is an unnormalised complex contour integral.  The checked result gives asymptotic coefficients/exact remainders, not normalization of positive measures or total variation. | **Not included.** |
| M1 two-root matching with the two explicit `C_m,C_n` terms | Adjacent-saddle remainders occur, but no checked theorem takes an inter-saddle distance to infinity in the R4 rescaled coordinate or gives this two-term real-root formula. | **Not directly included.** |
| T3 separated-coalescing original-variable expansion | Fixed `f` is required throughout the checked construction.  No theorem on a path where roots approach while the large parameter grows was located on the recovered theorem pages. | **Not directly included.** |
| R4 hypotheses | The source requires complex analyticity of both phase and amplitude and its steepest-descent geometry.  R4 T1--T3 require only bounded continuity of `rho` and integrate on the real line. | Neither set of hypotheses contains the other without additional work; there is no direct instantiation claim. |

This comparison must not be inverted: a non-inclusion under the checked fixed-phase
theorem is a scope mismatch, **not** evidence that R4 is new.  It does establish
that calling arbitrary-order degeneracy or multiple adjacent saddles a new R4
ingredient would be false.

## Additional searches and recovery boundary

The following direct searches were run through Crossref/OpenAlex on 2026-09-14:

```text
"degenerate critical points laplace method"
"Laplace integrals degenerate stationary point uniform asymptotic"
"degenerate minima Laplace asymptotics multiple minima"
"coalescing degenerate stationary points"
"uniform asymptotic expansion degenerate saddle point"
```

They recovered the Bennett et al. DOI above and the older direct comparator:

* N. Bleistein, *Uniform asymptotic expansions of integrals with stationary
  point near algebraic singularity*, **Comm. Pure Appl. Math.** 19 (1966),
  DOI [`10.1002/cpa.3160190403`](https://doi.org/10.1002/cpa.3160190403).

For the latter, Crossref supplied bibliographic metadata but the Wiley PDF endpoint
returned an HTML access page rather than a PDF during this audit.  No theorem page
was read.  Moreover, its title says “algebraic singularity”, which is not enough to
identify it with an algebraically *degenerate stationary point*.  It is therefore
recorded as **unread**, not as positive or negative priority evidence.

The search also located literature on degenerate saddles in oscillatory/complex
steepest-descent settings and on nonquadratic saddles in metastability.  Those records
were not used here because no theorem page was recovered that simultaneously states
a real-Laplace, parameter-uniform, permanently-degenerate multiple-minimum result.
They remain leads, not comparators.  Failed retrievals and broad metadata searches
cannot establish absence of a theorem.

## Audit decision and next gate

The R4 scalar package remains **`priority_unverified`**.  Bennett et al. is enough
to rule out any claim that the project introduced arbitrary-order degenerate
multi-saddle asymptotics.  It does not, from the checked pages, settle whether a
prior theorem subsumes the particular double scaling, the TV law, or T3.

Before R4 can make an originality, firstness, or Q2-readiness claim, recover a
primary theorem page for a *parameter-uniform real Laplace* family with two or
more already-degenerate minima (or a theorem demonstrably reducible to it), then
compare the following explicitly: its parameter region; its regularity assumptions;
its scaling; whether it controls normalized laws; and whether it proves a separated
two-parameter expansion.  A continuing failure to find that source remains a search
gap and must never be promoted to a novelty conclusion.
