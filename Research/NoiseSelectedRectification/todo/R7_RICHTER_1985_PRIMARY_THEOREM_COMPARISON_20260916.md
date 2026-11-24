# R7 Richter 1985 primary-source theorem comparison (2026-09-16)

Status: **primary text already recovered and re-checked today (2026-09-16);
source is NOT marked `source_limited`** for the canonical 1985 ZAA article
that the project treats as the R7 comparator. The recovery reproduces the
2026-09-14 audit file. Verdict: hypothesis-by-conclusion test confirms that
the checked primary statements of the comparator do **not** instantiate the
R7 family. The comparison is, however, **bounded to one readable article**
and does not exhaust the joint hypothesis/conclusion literature; R7 priority
remains **`priority_unverified`**.

> Caveat on the original prompt. The prompt mentions
> "Richter, W. (1985), 'Limit theorems for large deviations of sums of
> independent random vectors'" as a candidate comparator. No paper with that
> exact title by W. (Wolf-Dieter) Richter was found in 1985. The candidate
> 1985 paper by Wolf-Dieter Richter that the project actually uses is the
> one already documented in `R7_RICHTER_1985_*`: *Laplace-Gauss Integrals,
> Gaussian Measure Asymptotic Behaviour and Probabilities of Moderate
> Deviations*, Z. Anal. Anwendungen 4(3) (1985), 257-267, DOI
> [10.4171/zaa/151](https://doi.org/10.4171/zaa/151). A second, closely
> related 1985 paper exists: *Remark on Moderate Deviations in the
> Multidimensional Central Limit Theorem*, Math. Nachr. 122 (1985),
> 167-173, Zbl [0583.60024](https://zbmath.org/0583.60024), and a coauthored
> ZAA 4(3) follow-up, Birndt-Richter, pp. 269-276 of the same issue.
> This comparison doc treats the primary ZAA article as the project's
> canonical comparator and notes the adjacent 1985 outputs without
> overclaiming their priority status.

## 1. Comparator identification

| Field | Value |
| --- | --- |
| Author | Wolf-Dieter Richter (Rostock) |
| Title | *Laplace-Gauss Integrals, Gaussian Measure Asymptotic Behaviour and Probabilities of Moderate Deviations* |
| Journal | *Zeitschrift fuer Analysis und ihre Anwendungen* (Z. Anal. Anwendungen) |
| Volume/issue | Vol. 4, No. 3 |
| Year | 1985 |
| Pages | 257-267 |
| DOI | [10.4171/zaa/151](https://doi.org/10.4171/zaa/151) |
| Publisher landing | [ems.press/journals/zaa/articles/14238](https://ems.press/journals/zaa/articles/14238) |
| Open PDF | <http://www.ems-ph.org/journals/show_pdf.php?issn=0232-2064&vol=4&iss=3&rank=8> |
| SHA-256 of retrieved PDF | `8d455ba7787d5cd0e1f176ba89850d1e2f9a941df1a3f2a92c3b459b98852595` |
| Pages (PDF) | 11 |
| Recovery status | recovered, audited twice (2026-09-14) |

## 2. Recovery method and provenance

The PDF was retrieved from the publisher's `show_pdf` endpoint on 2026-09-14
and stored at `/tmp/r7_richter_1985.pdf`. A fresh independent audit on the
same day re-downloaded to
`/tmp/r7_richter_independent_audit_20260914/richter.pdf` and confirmed the
SHA-256. Today's web search via `WebSearch` independently corroborated the
journal, volume, pages, DOI, and abstract through:

- the EMS press article landing page (link above),
- zbMATH index entry [0583.60024](https://zbmath.org/0583.60024) (a closely
  related Math. Nachr. 1985 paper by the same author),
- the ResearchGate profile of Wolf-Dieter Richter at University of Rostock.

No content of the primary PDF was re-derived from a search snippet; every
checked statement below was extracted via `pdftotext -layout` from the
publisher PDF and is recorded with a page locator. Source is therefore
**primary**, not secondary; `source_limited` does not apply to the canonical
1985 ZAA article.

## 3. Comparator statement (the checked primary text)

| Locator | Verified statement in the primary text |
| --- | --- |
| p. 257, abstract | "There is given a general Gaussian measure representation on arbitrary finite dimensional Borel sets ... assertions are derived about the Gaussian measure asymptotic behaviour on Borel sets whose distance from the origin tends to infinity. Also two specific multivariate moderate deviation limit theorems for sums of i.i.d. random vectors are deduced." |
| pp. 257-259, definition (1), Lemma 1, Theorem 1 | Defines the Laplace-Gauss integral `I(lambda) = integral_{lambda A} exp(-|x|^2/2) dx` for a Borel set `A`. Theorem 1 gives an exact radial/spherical representation of `I(lambda)` through the spherical fraction of `A` at each radius. |
| pp. 260-262, Corollaries 1-3 | For families `A(lambda)` whose radial fraction is identically one and whose closest radius `a(lambda)` is bounded below, the displayed asymptotic is of the form `I(lambda) ~ const * lambda^(k-2) exp(-lambda^2 a(lambda)/2)`. |
| pp. 262-264, Section 3, Lemmas 2-6 | Section 3 is expressly about Borel sets whose distance from the origin tends to infinity. Lemma 2 gives the standard Gaussian exterior-ball tail. Lemmas 3-6 give thin-shell, orthant, and ellipsoid tail formulas. |
| pp. 265-266, Theorems 2-3 | Apply the set-probability estimates to moderate deviations of iid-vector sums, yielding uniform scalar probability approximations under displayed tail assumptions. |

## 4. R7 statement (the test target)

The R7 comparator target is the explicit family in
`manuscript/r2_beta_phase/log_tail_main.tex` and
`manuscript/r2_beta_phase/log_tail_section.tex`:

```text
a_alpha(x) = exp(-x^2/2) (1+x^2)^alpha,
F_alpha(x,y) = a_alpha(x) y,
Pi_epsilon(dx dy) proportional to
  exp(-F_alpha(x,y)^2/(2 epsilon^2)) phi(x) phi(y) dx dy.
```

The likelihood-rate zero set is the fixed, noncompact regular line
`{(x,0): x in R}`. At finite `x`, the normal coefficient is nonzero, while
`a_alpha(x)` tends to zero as `abs(x)` tends to infinity. The R7 result has a
three-regime evidence classification and, in the nonintegrable regimes, a
normalized escaping marginal, with a critical `epsilon log log(1/epsilon)`
scale and a total-variation limit in a logarithmic escape coordinate. It is
not a theorem about arbitrary noncompact fibres.

## 5. Hypothesis-by-conclusion test

| R7 material feature | Richter 1985 ZAA theorem-page statement | Result of test |
| --- | --- | --- |
| A fixed noncompact zero fibre of a likelihood rate | The source begins from a Borel set `A` (or a moving family `A(lambda)`) and the quadratic Gaussian exponent. No checked result assumes a zero set of an additional likelihood. | **Not supplied.** The escape geometry is a moving event, not R7's fixed line `y=0`. |
| Normal coercivity positive at finite base points and tending to zero only along the fibre at infinity | The radial representation and set-tail lemmas use the fixed isotropic Gaussian quadratic form. | **Not supplied.** No transverse coefficient comparable to `a_alpha(x)` occurs in the displayed statements. |
| Three-regime tail-exponent transition and `epsilon log log(1/epsilon)` evidence normalizer | The displayed asymptotics are Gaussian moving-set tails and moderate-deviation estimates. | **Not supplied.** No R7 `alpha` family or critical logarithmic-coordinate normalization was read. |
| Normalized probability law with outward escaping mass | Theorems 1-3 give scalar integrals/probabilities. | **Not supplied.** The source has no checked posterior/marginal rescaling theorem. |
| Total-variation convergence in an escape coordinate and two-sided tail weights | No such conclusion appears in the checked theorem pages. | **Not supplied.** |

## 6. Honest verdict

- **Comparator identified and recovered.** The 1985 ZAA paper by
  Wolf-Dieter Richter is the canonical R7 comparator of record in the
  project's `R7_RICHTER_1985_*` files. The full primary text was retrieved
  from the publisher PDF and audited twice on 2026-09-14; today's web
  search independently confirmed the bibliographic record. Primary recovery
  URL: <http://www.ems-ph.org/journals/show_pdf.php?issn=0232-2064&vol=4&iss=3&rank=8>.
  SHA-256: `8d455ba7787d5cd0e1f176ba89850d1e2f9a941df1a3f2a92c3b459b98852595`.
  Status: **NOT `source_limited`** for the canonical 1985 ZAA article.

- **Comparison verdict.** The hypothesis-by-conclusion test of section 5
  confirms the existing 2026-09-14 audit: the checked statements of the
  primary text do not instantiate the R7 family. The source supplies
  adjacent primary evidence about Gaussian probabilities of moving distant
  sets and multivariate moderate deviations, but its theorem objects and
  hypotheses do not contain a fixed noncompact likelihood zero fibre, a
  tail-degenerate transverse coefficient, an R7 phase transition, or an
  escape-coordinate total-variation conclusion.

- **Prompt caveat on "Richter, W. (1985), Limit theorems for large
  deviations of sums of independent random vectors".** No paper with that
  exact title by W. Richter was found in 1985. The project-comparator
  1985 paper is the ZAA article above; the Math. Nachr. 122 (1985), 167-173
  remark is a candidate adjacent 1985 comparator but is **not** the
  canonical R7 comparator and has not been PDF-recovered today. It is
  noted for completeness only.

- **Bounded scope.** This comparison narrows one direct adjacent class
  (moving Gaussian sets with distance tending to infinity) and is one
  readable article of record. It does not exhaust the joint
  hypothesis/conclusion literature. The known checked sources do not
  establish that no theorem outside this comparator covers the joint R7
  object, so R7 priority status remains **`priority_unverified`**.

- **No Q2/priority/originality claims.** This is a comparator record only.
  It neither reports an exhaustive literature screen, nor licenses a claim
  of firstness, originality, Q2 status, or submission readiness.

## Adjacent 1985 Richter outputs (not the canonical R7 comparator)

These are noted for completeness only; their PDF primary texts were not
recovered today and they are not used as the R7 comparator of record.

- W.-D. Richter, *Remark on Moderate Deviations in the Multidimensional
  Central Limit Theorem*, Math. Nachr. 122 (1985), 167-173, Zbl
  [0583.60024](https://zbmath.org/0583.60024). Abstract states a way to
  describe Borel sets whose standardized Gaussian measures tend to zero at
  the same order as distances from the origin tend to infinity. Not PDF
  recovered today.

- H. Birndt, W.-D. Richter, *Vergleichende Betrachtungen zur Bestimmung
  des asymptotischen Verhaltens mehrdimensionaler Laplace-Gauß-Integrale*,
  Z. Anal. Anwendungen 4(3) (1985), 269-276. Same ZAA issue as the
  canonical comparator. Not PDF recovered today.

## Reproduction commands (for any future re-audit)

```sh
curl -L --fail --silent --show-error \
  'http://www.ems-ph.org/journals/show_pdf.php?issn=0232-2064&vol=4&iss=3&rank=8' \
  -o /tmp/r7_richter_1985.pdf
sha256sum /tmp/r7_richter_1985.pdf
pdfinfo /tmp/r7_richter_1985.pdf
pdftotext -layout /tmp/r7_richter_1985.pdf /tmp/r7_richter_1985.txt
```