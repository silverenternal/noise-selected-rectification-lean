# R7 Hwang 1980 normalized-Laplace candidate intake

Status: **a closer additional primary source has been identified, but its
theorem text has not been recovered in this environment; no theorem-level
non-inclusion or priority conclusion follows.**  This record advances the
R7 priority gate only by preserving a reproducible candidate and its precise
remaining read task.  R7 remains **`priority_unverified`**.

## Exact R7 result to test

The object is Theorem `thm:log-tail` in
`manuscript/r2_beta_phase/log_tail_section.tex:4-56`.  For

```text
a_alpha(x) = exp(-x^2/2) (1+x^2)^alpha,
F_alpha(x,y) = a_alpha(x)y,
P_(alpha,epsilon)(dx dy) proportional to
  exp(-F_alpha(x,y)^2/(2 epsilon^2)) phi(x) phi(y) dx dy,
```

the zero fibre is the noncompact line `{(x,0): x in R}` and the normal
coefficient tends to zero only as `|x| -> infinity`.  At `alpha=1/2`, the
claimed exact-family conclusion is

```text
Z_(1/2)(epsilon) / (epsilon log(1+T_L)) -> 1/sqrt(2 pi),
(sgn X, log(1+X^2)/log(1+T_L)) ->_TV
  Unif{-1,+1} tensor Unif(0,1).
```

These are the comparison requirements.  A citation that merely proves a
weak limit near a compact minimizer, a scalar Laplace normalizer, or a local
normal approximation does not subsume them.

## Identified additional primary source

Chii-Ruey Hwang, *Laplace's Method Revisited: Weak Convergence of
Probability Measures*, **The Annals of Probability** 8(6) (1980), DOI
[10.1214/aop/1176994579](https://doi.org/10.1214/aop/1176994579).

Stable primary routes:

* [publisher landing route](https://projecteuclid.org/journals/annals-of-probability/volume-8/issue-6/Laplaces-Method-Revisited-Weak-Convergence-of-Probability-Measures/10.1214/aop/1176994579.full)
* [publisher PDF route](https://projecteuclid.org/journals/annals-of-probability/volume-8/issue-6/Laplaces-Method-Revisited-Weak-Convergence-of-Probability-Measures/10.1214/aop/1176994579.pdf)
* [Crossref metadata](https://api.crossref.org/works/10.1214/aop/1176994579)
* [OpenAlex work record](https://api.openalex.org/works/https://doi.org/10.1214/aop/1176994579)

This is a materially closer candidate than the compact-support scalar
logarithmic-integral records because its title and abstract concern **weak
convergence of normalized probability measures** under Laplace weighting.
That proximity is a screening criterion, not a theorem comparison.

## What was actually checked on 2026-09-14

The returned OpenAlex abstract says that `Q` is a probability on the Borel
sigma-field of `R^n`, `H` is continuous, and Laplace's method is interpreted
as weak convergence of probabilities.  Its final sentence states that when
the minimizer set `N` is a union of **smooth compact manifolds** and `Q`
satisfies additional conditions, the limiting probability can be written in
terms of intrinsic measures on the highest-dimensional manifolds.

Thus the accessible source metadata establishes the following limited,
page-free comparison:

| Required R7 feature | Hwang text actually accessible here | decision |
| --- | --- | --- |
| normalized probability-law Laplace framework | Explicit in the title and OpenAlex abstract | relevant candidate |
| noncompact minimizer fibre and escaping mass | The accessible special-case description instead says a union of smooth **compact** manifolds | no supporting theorem text recovered |
| critical `epsilon log log(1/epsilon)` normalizer | not present in accessible metadata | no supporting theorem text recovered |
| three tail-exponent regimes | not present in accessible metadata | no supporting theorem text recovered |
| total-variation limit in an escaping coordinate | accessible description says weak convergence, not TV | no supporting theorem text recovered |

The last four cells are deliberately not called non-inclusion: an abstract is
not a replacement for the printed hypotheses and theorem conclusion.

## Recovery checks and boundary

The following responses were retained locally on 2026-09-14:

| retained response | SHA-256 | check |
| --- | --- | --- |
| `/tmp/r7_hwang_crossref.json` | `b7b19cc069a6116f0c89fe49002d6f7cd12c734eb0195b95bcb211e6ee5d159e` | Crossref identifies DOI, title, author, journal, volume 8, issue 6, and the Project Euclid full-text route. |
| `/tmp/r7_hwang_openalex.json` | `09fbbd7577a28eca7eaacf90a2f0aacd7b135ef4031fa5891c2b156a5f39aa3b` | OpenAlex identifies the published-version PDF route and supplies the abstract quoted above. |
| `/tmp/r7_hwang.html` | `2d92c9cb4e786ed1c27de1a8077e40ea13881764050b2bd9e5a4fbb3c828554f` | The publisher landing request returned an Incapsula challenge page, not article text. |
| `/tmp/r7_hwang_headers.txt` | `cea2730e7f4fc0acc41ede090958ffb730ca645d57d4412cc6f668300f245904` | It records HTTP 200 with `content-type: text/html` and a 1165-byte challenge response. |

The direct PDF route and the Crossref `download/pdf_1/euclid.aop/1176994579`
route produced the same challenge HTML in this environment.  No PDF page,
theorem number, or theorem wording was recovered.  Accordingly, no exact
Hwang theorem/page comparison exists yet, and this candidate cannot clear the
priority gate.

## Required next atomic action

Recover a legitimate readable copy of the published article, then record:

1. printed page range and PDF hash;
2. every theorem/proposition defining the tilted probability and its
   hypotheses, with printed page locators;
3. whether compactness of the minimizer set is an actual hypothesis of the
   relevant theorem or only a special explicit formula;
4. a feature-by-feature comparison against `log_tail_section.tex:17-56`,
   including escape to infinity and TV versus weak convergence.

Until those four checks are complete, this source is a **high-value primary
candidate**, not evidence of novelty, non-inclusion, firstness, or
submission readiness.
