# R7 logarithmic-tail: primary-text recovery and theorem comparison

Status: **primary-text progress; priority still unverified.** This audit recovers original Russian texts for the closest logarithmic-Laplace citations and compares their displayed theorems to the exact R7 family. It is neither an exhaustive search nor a firstness claim.

## Current-use note (2026-09-14)

The Watanabe column and author-manuscript section below preserve the state of
this earlier recovery.  The published 2001 PDF and its Theorems 1--2 have
since been recovered and checked directly in
`R7_WATANABE_2001_JOURNAL_COMPARATOR_20260914.md`.  Accordingly, the earlier
"journal-version equivalence unverified" wording is superseded for those
displayed theorems.  This narrower source update does not resolve broader
priority: R7 remains `priority_unverified`.

## Object tested

For independent standard Gaussians `X,Y`, put

```text
a_alpha(x) = exp(-x^2/2) (1+x^2)^alpha,
F_alpha(x,y) = a_alpha(x)y,
Z_alpha(epsilon) = E exp(-F_alpha(X,Y)^2/(2 epsilon^2)).
```

The exact-family calculation in `R2_BETA_LOG_TAIL_PROOF_REPAIR_20260914.md` has the noncompact regular zero fibre `{y=0}`. Its finite-point normal derivative is nonzero, but tends to zero at infinity; leading mass escapes. At `alpha=1/2` its record has an `epsilon log log(1/epsilon)` normalizer and a TV limit in a logarithmic escape coordinate. These, not merely a logarithm, are the comparison targets.

## Reproducible primary copies

All links below are primary article pages. Retrieval was on 2026-09-14. In this environment, `curl --tlsv1.2 --http1.1 -L` downloaded the Russian scans; `pdftotext -layout` was used only to navigate them.

| source | stable locator and recovered copy | identity check |
| --- | --- | --- |
| V. P. Maslov and M. V. Fedoryuk, *Mat. Zametki* 30:5 (1981), 763--768; *Math. Notes* 30:5 (1981), 880--883 | [Math-Net article](https://www.mathnet.ru/eng/mzm10068), [PDF](https://www.mathnet.ru/php/getFT.phtml?jrnid=mzm&paperid=10068&what=fullt&option_lang=eng), DOI [10.1007/BF01140224](https://doi.org/10.1007/BF01140224) | six-page scan, SHA-256 `ca88d2f3e9fa664f127270f8a223bde93fd17e75b71327326f95a4aeb15d7587` |
| A. M. Chebotarev, *Mat. Zametki* 34:2 (1983), 273--282; *Math. Notes* 34:2 (1983), 620--625 | [Math-Net article](https://www.mathnet.ru/eng/mzm5794), [PDF](https://www.mathnet.ru/php/getFT.phtml?jrnid=mzm&paperid=5794&what=fullt&option_lang=eng), DOI [10.1007/BF01141780](https://doi.org/10.1007/BF01141780) | ten-page scan recovered and transcribed below |
| S. Watanabe, *Neural Computation* 13:4 (2001), 899--933 | primary DOI [10.1162/089976601300014402](https://doi.org/10.1162/089976601300014402), [Crossref deposited record](https://api.crossref.org/works/10.1162/089976601300014402), [OpenAlex record](https://api.openalex.org/works/https://doi.org/10.1162/089976601300014402), and recovered May 2000 CiteSeerX author manuscript | author Theorems 1--2 read; equivalence to published theorem pages unverified |

## Maslov--Fedoryuk 1981: recovered statements

Russian p. 763 gives

```text
F(lambda) = integral_R^n phi(x) exp(lambda S(x)) dx,  lambda > 0.
```

The stated assumptions immediately before Theorem 1 are: `S` is real and continuous on `R^n`; `phi` is measurable, compactly supported, and bounded; and `phi(x) >= delta > 0` near the set where `S` achieves its maximum `M`.

**Theorem 1** (Russian pp. 763--764; English pp. 880--881) states

```text
lim_(lambda -> infinity) log F(lambda) / lambda = max_(x in supp phi) S(x).
```

Set `R_c = {x in supp phi : S(x) > M-c}` and let `V(c)` be its volume. **Theorem 2** (Russian pp. 764--765; English pp. 881--882) adds `lim_(c -> 0) log V(c)/log c = alpha > 0` and concludes

```text
log F(lambda) = M lambda - alpha log lambda + o(log lambda).
```

**Theorem 3** (Russian pp. 766--767; English pp. 883 and following) is a Tauberian converse: under the prior assumptions, `V(0)=0`, and this displayed asymptotic formula, it recovers the volume-limit condition. This is a translation of the displayed Russian statements, not an inference from title.

It does **not** directly instantiate R7. The amplitude is fixed and compactly supported, and is uniformly positive near its maximizing set. R7 instead has an unbounded coordinate, escaping mass, and a Gaussian prior density tending to zero along that escape. A fixed compact truncation changes its limit. Theorem 2 supplies only `o(log lambda)`, so it supplies neither the R7 `log log` normalizer nor a normalized-probability/TV conclusion. This is non-inclusion of the checked theorem, not absence of an applicable extension.

## Chebotarev 1983: recovered statements

The paper begins (Russian p. 273, equation (1)) with

```text
I(epsilon) = epsilon^(-n/2)
  integral_R^n exp(-S(x)/epsilon) phi(x) dx.
```

**Theorem 1** (Russian pp. 273--274; English pp. 620--621) assumes:

1. `phi` is compactly supported, nonnegative, and absolutely integrable.
2. In `M=supp phi`, there is a measurable closed null set `M*` admitting a touching `alpha`-spike, such that every `y in M minus M*` has `S*=inf S < S(y)` and `S(y)-S* < C_S rho(y,M*)^gamma` for positive constants.
3. At a touching point `x*`, `phi(y)>C_phi |y-x*|^kappa` on the spike, with `kappa in (-n,infinity)`.

It concludes that a constant `r_0` exists such that

```text
log I(epsilon) = -S*/epsilon + r_0 log epsilon + o(log epsilon).
```

Theorem 2 (Russian pp. 275--276; English pp. 622--623) gives an existence criterion for the finite degeneration invariant defined from sublevel-set measures. The following proposition derives its finiteness from Theorem-1 hypotheses. Neither supplies a moving escape coordinate or a probability law.

This also does **not** directly instantiate R7: compact support makes `M=supp phi` bounded, while R7's leading sublevel mass travels through an unbounded regular fibre. Its conclusion has no `alpha=1/2` trichotomy, no `log log` normalizer, and no normalized-measure convergence in TV or another named topology. Its generality in local measurable data is an adverse warning against claiming logarithmic Laplace asymptotics themselves as novel.

## Watanabe author manuscript: recovered statement and version boundary

A readable May 2000 author manuscript is recovered through the CiteSeerX
archive capture recorded in `R7_WATANABE_2001_PRIMARY_TEXT_ACCESS_AUDIT_20260914.md`.
Its Theorems 1--2 concern iid-sample expected free energy and, in Theorem 2,
a compactly supported smooth prior. The checked conclusion has the
singular-learning form

```text
lambda_1 log n - (m_1-1) log log n + constant,
```

with quantities determined by singularities and resolution of singularities.
This is classical singular-learning `log log` context. The author theorem
does not state R7's deterministic noncompact Gaussian evidence, exact
constant, escape coordinate, or TV law. Its equivalence to the 2001 journal
version remains unverified. It is checked non-inclusion for the displayed
author-manuscript theorems, not a priority conclusion or a complete
comparison to the published paper.

## Comparison result

| R7 feature | Maslov--Fedoryuk | Chebotarev | Watanabe accessible record | disposition |
| --- | --- | --- | --- | --- |
| noncompact fixed domain and escaping leading mass | compact support excludes it | compact support excludes it | iid expected-free-energy model with compact smooth prior in Theorem 2 | Russian and author theorems do not subsume R7 at checked scope |
| regular fibre whose normal scale vanishes only at infinity | absent | absent | no such fixed small-noise fibre statement | no direct coverage recovered |
| `(1+x^2)^alpha` tail and three regimes | absent | absent | no exact tail family statement | no direct coverage recovered |
| `epsilon log log(1/epsilon)` | only a `log lambda` second scale plus `o(log lambda)` | only a `log epsilon` scale plus `o(log epsilon)` | expected free energy has `log log n` with `O(1)` remainder | `log log` alone is classical context, never novelty evidence |
| explicit normalized escaping TV law | absent | absent | not stated | no direct comparator recovered |

The prior status "theorem text unread" is improved to checked **non-inclusion of the displayed Russian theorems and Watanabe author-manuscript theorems**. It does not establish firstness: further sources or extensions can cover R7, and the published Watanabe theorem-page equivalence remains unverified. The correct state remains **`priority_unverified`**; this evidence alone does not make R7 submission ready.

## Bounded comparator-discovery replay

On 2026-09-14, a candidate-locator replay attempted three OpenAlex searches
for noncompact/minimum-at-infinity/unbounded-degenerate Laplace terms. Each
returned only an anonymous-search rate-limit JSON response, with no work
records. Two independent Crossref bibliographic queries for the same
noncompact and unbounded-domain terms then failed during TLS/connection read
before a response body was written. These attempts recover neither a new
candidate citation nor primary theorem text. They are a network/discovery
boundary only, and do not support a non-inclusion, search-exhaustion, or
priority conclusion.

Two independent Semantic Scholar graph-search queries for `Laplace
asymptotics noncompact minimum` and `Laplace integrals escape infinity` also
returned only HTTP `429` rate-limit JSON responses (both SHA-256
`65ab993d12c5c2cc9b68e6da2bb79b326930283e520363ffcdc145f88cd5a148`). They
likewise supplied no candidate record or primary text. The direct-comparator
discovery subtask is therefore currently **source-rate-limited**, while R7's
mathematical and priority status remain unchanged.

## Lexical discovery replay

After the rate-limited searches, a bounded 2026-09-14 metadata replay queried
OpenAlex for `Laplace asymptotics noncompact minimum` and Crossref for
`Laplace integral minimum at infinity`. OpenAlex returned a readable JSON
response (SHA-256
`79c9a537c271960d5ea305df221a5100c4ae92e7344dd57870e1de51056d5fc2`), but
the listed results concerned the Laplace operator, noncompact Riemannian
manifolds, heat kernels, gauge theory, or unrelated statistical mechanics.
The Crossref response (SHA-256
`07f05b785443b648291d681588d32b2a95f1caa46eccf012ba22e730b3266c27`) likewise
returned Laplace transforms, infinity-Laplace equations, and an unspecific
1968 title, without a recovered theorem text for an R7-type integral.

This is a lexical-discovery boundary, not a literature search, theorem
comparison, non-inclusion, or priority result. It only rules out treating
these broad metadata queries as a source gate; R7 remains
`priority_unverified`.
