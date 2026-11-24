# R7 Piterbarg--Fatalov Math-Net primary-theorem comparison (2026-09-14)

Status: **a readable primary English text was recovered and its relevant
theorem pages were checked.** This is a bounded, theorem-level comparison.
It does not establish priority, novelty, an exhaustive literature screen, a
general noncompact theorem, Q2 fitness, or submission readiness.

## Comparison object and decision rule

The R7 object is the explicit Gaussian small-noise family in
`manuscript/r2_beta_phase/log_tail_section.tex`, together with the stated
log-power refinements. Its likelihood minimum set is the noncompact line
`{(x,0): x in R}`. In its escape phases, normal coercivity is positive at each
finite base point but decays at infinity, and the result is a normalized
total-variation limit only after an escape-dependent coordinate change.

A primary result directly includes this object only if its displayed
hypotheses and conclusion collectively permit: a noncompact minimum set (or
escaping leading mass), degeneration of normal coercivity at infinity, and a
normalized escape-law conclusion. A scalar exact asymptotic with a compact
minimum manifold does not meet that test.

## Recovered primary text and identity check

The source is V. I. Piterbarg and V. R. Fatalov, *The Laplace method for
probability measures in Banach spaces*, *Russian Mathematical Surveys* 50(6)
(1995), 1151--1239, DOI
<https://doi.org/10.1070/RM1995v050n06ABEH002635>.

The IOP route used in the earlier recovery record was subscription HTML. A
separate legitimate primary archive is the Math-Net article page
<https://www.mathnet.ru/eng/rm1122>. It identifies the authors, English title,
journal, volume, issue, printed pages, DOI, original Russian version, and its
English-version PDF link:

<https://www.mathnet.ru/php/getFT.phtml?jrnid=rm&paperid=1122&what=fullteng&option_lang=eng>.

On 2026-09-14 the latter route produced retained PDF bytes at
`/tmp/r7_pf_mathnet_english_20260914.pdf`:

| check | result |
| --- | --- |
| first eight bytes | `%PDF-1.4` |
| SHA-256 | `01d4b097ecd4428359011e2af469774aea68a88953d336729fe7d3f4c4f8b52a` |
| `pdfinfo` page count | 89 |
| printed-page span visible in text | 1151--1239 |
| extracted first page | title, both authors, `Russian Math. Surveys 50:6 1151--1239`, and contents |

The local `file` utility reports 530 pages from the PDF structure, while
`pdfinfo` and the visible consecutive printed-page span both give 89. The
comparisons below use visible printed page locators, not that conflicting
heuristic.

Reproduction:

```sh
curl -L --max-time 120 -A 'Mozilla/5.0' -sS \
  'https://www.mathnet.ru/php/getFT.phtml?jrnid=rm&paperid=1122&what=fullteng&option_lang=eng' \
  -o /tmp/r7_pf_mathnet_english_20260914.pdf
head -c 8 /tmp/r7_pf_mathnet_english_20260914.pdf | xxd
sha256sum /tmp/r7_pf_mathnet_english_20260914.pdf
pdfinfo /tmp/r7_pf_mathnet_english_20260914.pdf | rg 'Pages|File size'
pdftotext -f 14 -l 23 -layout \
  /tmp/r7_pf_mathnet_english_20260914.pdf \
  /tmp/r7_pf_mathnet_pp1164_1173_20260914.txt
```

## Theorem pages read

The source itself is a survey and attributes the Hilbert-space manifold result
to Ellis--Rosen `[167], II`; it nonetheless states the hypotheses and the
conclusion on its printed pages 1167--1168.

| primary locator read | stated content | R7 comparison |
| --- | --- | --- |
| Printed p. 1164, equations (3.1)--(3.3), conditions (A1)--(A3); pp. 1165--1167, Theorems 3.1--3.2 and Lemma 3.1 | For `J_u(H)=integral f(x) exp(-u^2 F(x)) dP_A(u x)` on a separable Hilbert space, the action is `G=F+I`. Conditions include an injective covariance, globally smooth `f,F` with stated growth, and a **unique** minimum for Theorem 3.1. Lemma 3.1 explicitly says the minimum set is compact under its lower bound. Theorems 3.1--3.2 are scalar asymptotic expansions for isolated nondegenerate or simply degenerate minima. | The checked isolated-minimum theorems do not apply to R7's full noncompact zero line. Their displayed conclusion is an unnormalized scalar expansion, not a normalized escape-coordinate TV law. |
| Printed pp. 1167--1168, Section 3.2, equation (3.8), condition (B1), Theorem 3.3 and principal term (3.9) | The source introduces the minimum set `M` as a smooth manifold and says it is **compact by Lemma 3.1**. It requires `A` injective; `f,F` smooth with `f` bounded; and `G''(x)>0` on each normal space `N_x` for every `x in M`. Theorem 3.3 then concludes that `M` is finite-dimensional and gives an asymptotic expansion whose leading term is a scalar manifold integral `u^(-k) integral_M f(x)c(x)dV_M(x)`. | R7's zero/minimum fibre is noncompact, so the compact-manifold premise fails. The R7 escape mechanism also has normal coercivity tending to zero at infinity, whereas this theorem requires strict normal positivity at every point of its compact `M`. The displayed conclusion has no normalized probability limit, escape coordinate, or total-variation statement. |
| Printed pp. 1169--1172, conditions (C1)--(C5), Theorem 3.4 and Lemmas 3.5--3.8 | The Banach-space boundary theorem assumes a closed `D`, a finite convex decomposition condition, and that `G` attains its minimum on `D` at **finitely many** boundary points; it then gives a scalar expansion. | It does not provide a theorem for R7's noncompact continuum of likelihood minima or its escaping normalized law. |

## Bounded inclusion result

The readable Piterbarg--Fatalov text supplies established primary context for
Gaussian Laplace integrals, compact minimum manifolds, and scalar exact
asymptotics. At the checked theorem scopes it does not directly instantiate
the exact R7 family:

| required R7 feature | checked Theorem 3.3 / 3.4 text | decision |
| --- | --- | --- |
| noncompact minimum fibre | Section 3.2 says `M` is compact; (C4) requires finitely many points | not supplied |
| coercivity allowed to decay along the fibre at infinity | Theorem 3.3 requires strict normal positivity on a compact `M` | not supplied |
| escaping leading mass | no escaping parametrization or conclusion stated | not supplied |
| normalized probability limit | stated conclusions are scalar integral asymptotics | not supplied |
| total variation in an escape coordinate | no such conclusion stated | not supplied |

This is only a non-inclusion finding for the printed statements just read. It
does not decide whether an unexamined theorem, a cited underlying
Ellis--Rosen source, or another reference covers R7.

## Remaining retrieval boundary

Hwang (1980) remains unread at theorem-page level under
`R7_HWANG_1980_PRIMARY_RETRIEVAL_BOUNDARY_20260914.md`. This successful
Piterbarg--Fatalov recovery replaces the earlier source-limited status for
that specific source only; it does not change the R7 route status from
`priority_unverified`.
