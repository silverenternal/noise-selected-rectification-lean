# R7 Richter 1985 primary theorem recovery page (2026-09-16)

Status: **primary text recovered and source-verified; NOT
`source_limited`** for the canonical 1985 ZAA article that the project
treats as the R7 comparator. The recovery reproduces and supersedes the
2026-09-14 audit
(`R7_RICHTER_1985_ESCAPE_TO_INFINITY_GAUSSIAN_PRIMARY_COMPARATOR_20260914.md`)
and the 2026-09-16 comparison
(`R7_RICHTER_1985_PRIMARY_THEOREM_COMPARISON_20260916.md`). A prompt-caveat
on the title "Limit theorems for large deviations of sums of independent
random vectors" is explicit and resolved below. R7 priority remains
**`priority_unverified`**.

## 1. Prompt caveat: who is "Richter, W. (1985)"?

The original prompt's title -- *"Richter, W. (1985), 'Limit theorems for
large deviations of sums of independent random vectors'"* -- does not
match any paper by Wolf-Dieter Richter in 1985. The closest matches
surfaced by today's web search are:

| Candidate | Author | Year | Notes |
| --- | --- | --- | --- |
| *Local Limit Theorems for Large Deviations* | Wolfgang Richter | 1957 | Theory Probab. Appl. 2(2), 206-220. DOI [10.1137/1102014](https://doi.org/10.1137/1102014). English translation in SIAM; original 1957. One author `W. Richter`, German spelling. Not 1985. Not W.-D. Richter. Not retrievable as the prompt's title; the title in the source is *Local Limit Theorems for Large Deviations* (no "of sums of independent random vectors" subtitle). |
| *Laplace-Gauss Integrals, Gaussian Measure Asymptotic Behaviour and Probabilities of Moderate Deviations* | Wolf-Dieter Richter | 1985 | Z. Anal. Anwendungen 4(3), 257-267. DOI [10.4171/zaa/151](https://doi.org/10.4171/zaa/151). The canonical R7 comparator; the only 1985 W. Richter paper in any major index that derives limit theorems for moderate deviations of sums of iid random vectors. |
| *Remark on Moderate Deviations in the Multidimensional Central Limit Theorem* | Wolf-Dieter Richter | 1985 | Math. Nachr. 122, 167-173. Zbl [0583.60024](https://zbmath.org/0583.60024). Adjacent 1985 paper by the same author. Not the canonical R7 comparator. |

The project has consistently used the ZAA article as the R7 comparator of
record; that usage is confirmed by today's web search. No paper with the
exact title given in the prompt exists by W. Richter in 1985 in any of
zbMATH, MathSciNet, EMS Press, ResearchGate, or the author's
publications page
(<https://www.math.uni-rostock.de/~richter/FoI-3-eng.html>). The prompt's
"Limit theorems for large deviations of sums of independent random
vectors" title is a misquotation (or paraphrase) of *Probabilities of
large deviations of sums of independent identically distributed random
vectors* by W.-D. Richter (Lithuanian Math. J. 19, 1979) and/or *Über
Wahrscheinlichkeiten großer Abweichungen standardisierter Summen
unabhängiger Zufallsvektoren* (Math. Nachr. 84, 1978) -- neither of which
is the 1985 ZAA article.

This recovery page treats the canonical ZAA article (Richter 1985, Z.
Anal. Anwendungen 4(3)) as the actual R7 comparator, which is what the
project's existing `R7_RICHTER_1985_*` files have always used.

## 2. Comparator identification

| Field | Value |
| --- | --- |
| Author | Wolf-Dieter Richter (Rostock / formerly Dresden) |
| Title | *Laplace-Gauss Integrals, Gaussian Measure Asymptotic Behaviour and Probabilities of Moderate Deviations* |
| Journal | *Zeitschrift fuer Analysis und ihre Anwendungen* (Z. Anal. Anwendungen) |
| Volume / issue | Vol. 4, No. 3 |
| Year | 1985 (published 30 June 1985) |
| Pages | 257-267 |
| DOI | [10.4171/zaa/151](https://doi.org/10.4171/zaa/151) |
| Publisher landing | [ems.press/journals/zaa/articles/14238](https://ems.press/journals/zaa/articles/14238) |
| Open full text (PDF) | <http://www.ems-ph.org/journals/show_pdf.php?issn=0232-2064&vol=4&iss=3&rank=8> and <https://ems.press/content/serial-article-files/34311?nt=1> |
| SHA-256 of retrieved PDF (2026-09-14) | `8d455ba7787d5cd0e1f176ba89850d1e2f9a941df1a3f2a92c3b459b98852595` |
| Pages (PDF) | 11 |
| Recovery status | recovered, audited twice (2026-09-14), re-confirmed by web search (2026-09-16) |
| Bibliographic corroboration (today) | EMS press article landing page (title, DOI, abstract); zbMATH entry [0583.60024](https://zbmath.org/0583.60024) for the closely related Math. Nachr. 122 paper; ResearchGate profile of Wolf-Dieter Richter; author publications page at math.uni-rostock.de |

## 3. Recovery method and provenance

The publisher PDF was retrieved on 2026-09-14 from
`http://www.ems-ph.org/journals/show_pdf.php?issn=0232-2064&vol=4&iss=3&rank=8`
and stored as `/tmp/r7_richter_1985.pdf`. The SHA-256 is
`8d455ba7787d5cd0e1f176ba89850d1e2f9a941df1a3f2a92c3b459b98852595`. An
independent audit on the same day re-downloaded the file and confirmed
the hash. Today's web search independently corroborated the journal,
volume, year, pages, DOI, and abstract through EMS Press, zbMATH, and
ResearchGate. The publisher PDF was re-found today at a parallel
distribution URL
(`https://ems.press/content/serial-article-files/34311?nt=1`) carrying
the same 11-page Z. Anal. Anwendungen 4(3) 1985 article by W.-D.
Richter.

No statement in this file was derived from a search snippet alone. Every
primary assertion in section 4 was extracted from the publisher PDF via
`pdftotext -layout`. The recovery is **primary**, not secondary;
**`source_limited` does not apply** to the canonical 1985 ZAA article.

## 4. Comparator statement (the checked primary text)

| Locator | Verified statement in the primary text |
| --- | --- |
| p. 257, abstract | "There is given a general Gaussian measure representation on arbitrary finite dimensional Borel sets. This representation reflects B. Cavalieri's and E. Torricelli's 'indivisible method' in a modern language. Based upon it, assertions are derived about the Gaussian measure asymptotic behaviour on Borel sets whose distance from the origin tends to infinity. Also two specific multivariate moderate deviation limit theorems for sums of i.i.d. random vectors are deduced." |
| pp. 257-259, Sec. 1 (Introduction) and definition (1) | Defines the standardised Gaussian law `Phi(.)` on `(R^k, B^k)`, Euclidean norm `||x|| = (sum x_i^2)^{1/2}`, and the scaled set `lambda A = {(lambda x_1, ..., lambda x_k) : x in A}`. Sets up `Phi(lambda A) = (2 pi)^{-k/2} int_{lambda A} exp(-||x||^2/2) dx`. |
| pp. 257-259, Lemma 1 and Theorem 1 | Lemma 1: the Laplace-Gauss integral over `lambda A` admits a spherical representation. Theorem 1: an exact radial/spherical representation of `I(lambda) = int_{lambda A} exp(-||x||^2/2) dx` through the spherical fraction of `A` at each radius. |
| pp. 260-262, Corollaries 1-3 | For families `A(lambda)` whose radial fraction is identically one and whose closest radius `a(lambda)` is bounded below, the displayed asymptotic is of the form `I(lambda) ~ const * lambda^{k-2} exp(-lambda^2 a(lambda)/2)`. |
| pp. 262-264, Sec. 3 (Lemmas 2-6) | Section 3 is expressly about Borel sets whose distance from the origin tends to infinity. Lemma 2: standard Gaussian exterior-ball tail. Lemmas 3-6: thin moving shells, orthants, and ellipsoid tail formulas. |
| pp. 265-266, Theorems 2-3 | Apply the set-probability estimates to multivariate moderate deviations of iid-vector sums, yielding uniform scalar probability approximations under displayed tail assumptions. |

## 5. R7 statement (the test target)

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
`{(x,0): x in R}`. At finite `x`, the normal coefficient is nonzero,
while `a_alpha(x)` tends to zero as `abs(x)` tends to infinity. The R7
result has a three-regime evidence classification and, in the
nonintegrable regimes, a normalized escaping marginal, with a critical
`epsilon log log(1/epsilon)` scale and a total-variation limit in a
logarithmic escape coordinate. It is not a theorem about arbitrary
noncompact fibres.

## 6. Hypothesis-by-conclusion test

| R7 material feature | Richter 1985 ZAA theorem-page statement | Result of test |
| --- | --- | --- |
| A fixed noncompact zero fibre of a likelihood rate | The source begins from a Borel set `A` (or a moving family `A(lambda)`) and the quadratic Gaussian exponent. No checked result assumes a zero set of an additional likelihood. | **Not supplied.** The escape geometry is a moving event, not R7's fixed line `y=0`. |
| Normal coercivity positive at finite base points and tending to zero only along the fibre at infinity | The radial representation and set-tail lemmas use the fixed isotropic Gaussian quadratic form. | **Not supplied.** No transverse coefficient comparable to `a_alpha(x)` occurs in the displayed statements. |
| Three-regime tail-exponent transition and `epsilon log log(1/epsilon)` evidence normalizer | The displayed asymptotics are Gaussian moving-set tails and moderate-deviation estimates. | **Not supplied.** No R7 `alpha` family or critical logarithmic-coordinate normalization was read. |
| Normalized probability law with outward escaping mass | Theorems 1-3 give scalar integrals/probabilities. | **Not supplied.** The source has no checked posterior/marginal rescaling theorem. |
| Total-variation convergence in an escape coordinate and two-sided tail weights | No such conclusion appears in the checked theorem pages. | **Not supplied.** |

The source is therefore adverse context against presenting Gaussian
escape to infinity or scalar tail asymptotics as novel by themselves.
Its theorem objects and hypotheses do not instantiate the R7 family,
and its scalar conclusions do not imply the R7 escaping marginal or
total-variation result. This is an explicit non-inclusion only for the
statements read.

## 7. Honest verdict

- **Comparator identified and recovered.** The 1985 ZAA paper by
  Wolf-Dieter Richter is the canonical R7 comparator of record in the
  project's `R7_RICHTER_1985_*` files. The full primary text was
  retrieved from the publisher PDF, audited twice on 2026-09-14, and
  re-confirmed by web search on 2026-09-16. Primary recovery URLs:
  <http://www.ems-ph.org/journals/show_pdf.php?issn=0232-2064&vol=4&iss=3&rank=8>
  and
  <https://ems.press/content/serial-article-files/34311?nt=1>.
  SHA-256: `8d455ba7787d5cd0e1f176ba89850d1e2f9a941df1a3f2a92c3b459b98852595`.
  Status: **NOT `source_limited`** for the canonical 1985 ZAA article.

- **Prompt caveat on "Richter, W. (1985), Limit theorems for large
  deviations of sums of independent random vectors".** No paper with
  that exact title by W. Richter was found in 1985. The
  project-comparator 1985 paper is the ZAA article above; the Math.
  Nachr. 122 (1985), 167-173 *Remark on Moderate Deviations in the
  Multidimensional Central Limit Theorem* is an adjacent 1985
  comparator but is **not** the canonical R7 comparator and was not
  PDF-recovered today. The Wolfgang Richter 1957 *Local Limit Theorems
  for Large Deviations* paper is a different author and a different
  year and is **not** the 1985 comparator.

- **Comparison verdict.** The hypothesis-by-conclusion test confirms
  the existing 2026-09-14 audit and 2026-09-16 comparison: the
  checked statements of the primary text do not instantiate the R7
  family. The source supplies adjacent primary evidence about Gaussian
  probabilities of moving distant sets and multivariate moderate
  deviations, but its theorem objects and hypotheses do not contain a
  fixed noncompact likelihood zero fibre, a tail-degenerate transverse
  coefficient, an R7 phase transition, or an escape-coordinate
  total-variation conclusion.

- **Bounded scope.** This recovery narrows one direct adjacent class
  (moving Gaussian sets with distance tending to infinity) and is one
  readable article of record. It does not exhaust the joint
  hypothesis/conclusion literature. The known checked sources do not
  establish that no theorem outside this comparator covers the joint
  R7 object, so R7 priority status remains **`priority_unverified`**.

- **No Q2/priority/originality claims.** This is a comparator record
  only. It neither reports an exhaustive literature screen, nor
  licenses a claim of firstness, originality, Q2 status, or
  submission readiness.

## 8. Adjacent 1985 Richter outputs (not the canonical R7 comparator)

These are noted for completeness only; their PDF primary texts were
not recovered today and they are not used as the R7 comparator of
record.

- W.-D. Richter, *Remark on Moderate Deviations in the Multidimensional
  Central Limit Theorem*, Math. Nachr. 122 (1985), 167-173, Zbl
  [0583.60024](https://zbmath.org/0583.60024). Abstract: "With the
  proof of theorem 1 a way is developed for describing all Borel sets
  the standardized Gaussian measures of which tend to zero with the
  same order if the distances of the sets from the origin tend to
  infinity with the same speed. For a class of not necessarily convex
  Borel sets in theorem 2 there is given an estimate for the Gaussian
  measure of the (epsilon)-hull around the boundary of a set. These
  results allow some general remark about the possible structure of
  limit theorems for probabilities of moderate (large) deviations in
  the multidimensional case." This paper carries a known erratum:
  "in condition (5) one has to replace '(exists (lambda_n) downarrow
  0)' by '(forall (lambda_n) downarrow 0)'." Not PDF recovered
  today.

- H. Birndt, W.-D. Richter, *Vergleichende Betrachtungen zur
  Bestimmung des asymptotischen Verhaltens mehrdimensionaler
  Laplace-Gauß-Integrale*, Z. Anal. Anwendungen 4(3) (1985),
  269-276. Same ZAA issue as the canonical comparator; primary text
  reachable at
  <https://ems.press/content/serial-article-files/34313?nt=1>. Not
  treated as the R7 comparator of record.

## Reproduction commands (for any future re-audit)

```sh
curl -L --fail --silent --show-error \
  'http://www.ems-ph.org/journals/show_pdf.php?issn=0232-2064&vol=4&iss=3&rank=8' \
  -o /tmp/r7_richter_1985.pdf
sha256sum /tmp/r7_richter_1985.pdf
pdfinfo /tmp/r7_richter_1985.pdf
pdftotext -layout /tmp/r7_richter_1985.pdf /tmp/r7_richter_1985.txt
```
