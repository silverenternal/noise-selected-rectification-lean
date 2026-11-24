# R7 Hwang (1980) fresh primary replay and current-scope audit

Status: **non-including at the checked theorem scope.** This is a fresh
primary-source replay of one close normalized-Laplace comparator against the
current R7 exact family, including its two-sided Borel sign criterion. It is
not an exhaustive search, a priority result, a claim of firstness, a Q2
classification, or a submission-readiness decision.

## Admission, target, and finite falsification test

This source-recovery atom serves the R7 direct-comparator gate in
`13_q2_one_week_high_originality_submission_directive_20260914.md`. Its
manuscript consequence is limited to validating the existing Hwang paragraph
in `manuscript/r2_beta_phase/log_tail_main.tex`, under ``Primary-source
comparison status''; no new theorem or manuscript claim is added.

The current comparison object is the fixed two-dimensional Gaussian family

```text
Phi_alpha(x,y) = (1/2) exp(-x^2) (1+x^2)^(2 alpha) y^2,
Pi_(alpha,epsilon)(dx dy) proportional to
  exp(-Phi_alpha(x,y)/epsilon^2) phi(x) phi(y) dx dy.
```

It has the noncompact zero fibre `N = R x {0}`.  The exact-family theorem
has three evidence regimes and, in its escape regimes, total-variation laws
after an unbounded rescaling or logarithmic coordinate.  The active extension
also permits bounded positive Borel branch coefficients and proves a
two-sided sign-marginal criterion for `eta <= 1`; it still does not assert a
general noncompact-fibre theorem.

The finite falsification test is literal.  Every positive sublevel set of
`Phi_alpha` contains `N`, so it is noncompact.  Further, `N` is neither a
finite set nor a compact smooth component.  Hence the R7 object fails both
the finite-minimum hypothesis of Hwang Theorem 2.1 and the compact-component
hypothesis of Hwang Theorem 3.1 before comparing constants, coordinates, or
the Borel branch functions.  This rules out direct instantiation of those
displayed theorems.

## Fresh recovery and reproducibility

The source is C.-R. Hwang, *Laplace's Method Revisited: Weak Convergence of
Probability Measures*, *The Annals of Probability* **8**(6) (1980),
1177--1182, DOI <https://doi.org/10.1214/aop/1176994579>.

On 2026-09-15, the live Project Euclid download endpoint returned HTML,
rather than PDF bytes.  The immutable Project Euclid capture listed by the
Wayback CDX service did return the published scan:

```text
CDX record:
20240916020521
https://projecteuclid.org/journalArticle/Download?urlId=10.1214%2Faop%2F1176994579&isResultClick=False
200 application/pdf

Replay PDF:
https://web.archive.org/web/20240916020521id_/https://projecteuclid.org/journalArticle/Download?urlId=10.1214%2Faop%2F1176994579&isResultClick=False
```

The replay object was a six-page, unencrypted PDF beginning `%PDF-1.3`, with
SHA-256

```text
b31a4ce8bbe48cfe628ebbf5e7e41889925b4ebb0bbddf102bed1ded07c61ecf
```

It is a scanned JSTOR digitization, so `pdftotext` recovers only the JSTOR
banner.  Pages corresponding to printed pp. 1179--1182 were rendered at 160
dpi and OCRed with `eng.traineddata` from the versioned `tessdata_fast`
repository.  The resulting concatenated OCR text has SHA-256

```text
a35d737a4c987023558f1be80cfd0575eebf07e7efe529598c6445d2aadb205c
```

The OCR was used to locate and re-read the rendered theorem pages, rather
than as the sole evidence for formula transcription.  Relevant direct OCR
strings include:

```text
printed p. 1179: THEOREM 2.1. If N = {x1, ..., xm}, det H''(xi) != 0 ...
printed p. 1180: THEOREM 3.1. Assume that N has finitely many components and
each component is a compact smooth manifold.
```

Reproduction commands:

```sh
curl -L --fail --silent --show-error -A 'Mozilla/5.0' \
  'https://web.archive.org/cdx/search/cdx?url=projecteuclid.org/journalArticle/Download%3FurlId%3D10.1214%252Faop%252F1176994579%26isResultClick%3DFalse&output=json&filter=statuscode:200&fl=timestamp,original,statuscode,mimetype,digest,length&collapse=digest'
curl -L --fail --silent --show-error -A 'Mozilla/5.0' \
  'https://web.archive.org/web/20240916020521id_/https://projecteuclid.org/journalArticle/Download?urlId=10.1214%2Faop%2F1176994579%26isResultClick%3DFalse' \
  -o /tmp/r7_hwang_1980.pdf
file /tmp/r7_hwang_1980.pdf
sha256sum /tmp/r7_hwang_1980.pdf
pdfinfo /tmp/r7_hwang_1980.pdf
pdftoppm -f 3 -l 6 -png -r 160 /tmp/r7_hwang_1980.pdf /tmp/hwang_page
```

## Hypothesis-by-conclusion comparison

| Checked primary locator | Hwang statement read | Current R7 comparison | decision |
| --- | --- | --- | --- |
| Printed p. 1179, Theorem 2.1 | `N={x_1,...,x_m}` and each Hessian determinant is nonzero; the conclusion is a weak limiting probability supported on those fixed minima. | `N=R x {0}` is a continuum, with a flat tangent direction. | **Excluded by the finite-minimum hypothesis.** |
| Printed pp. 1179--1180, start of Section 3 | Hwang assumes finitely many smooth components and introduces a tubular neighbourhood for a compact smooth manifold. | The one R7 component is an unbounded line; its normal coefficient tends to zero at infinity. | **Excluded by the compact-base geometry.** |
| Printed p. 1180, Theorem 3.1; proof on pp. 1180--1182 | The theorem explicitly assumes finitely many components, each a compact smooth manifold, with nonzero normal Hessian determinant; its conclusion is ordinary weak convergence on the highest-dimensional components with an intrinsic-measure density. | The R7 normal Hessian is `exp(-x^2)(1+x^2)^(2 alpha)`, which is positive at finite `x` but has infimum zero on its noncompact minimum line. | **Excluded by literal compactness; no uniform normal lower bound is available.** |
| Printed pp. 1177--1178, normalized `P_theta` setup and tightness propositions | The paper studies normalized exponential tilts and gives compact-sublevel/tightness mechanisms. | R7 is also a normalized tilt, but every positive sublevel contains the unbounded zero line and the escape regimes are deliberately non-tight in the original coordinate. | Shared normalized form is contextual only. |
| Theorems 2.1 and 3.1 conclusions | Both conclusions are ordinary weak limits in the original state space. | R7 proves exact evidence scales and total variation after a family-dependent escape coordinate; the extension has arbitrary bounded Borel branch coefficients and an iff sign criterion. | **Not supplied.** No checked Hwang theorem gives an escape coordinate, TV conclusion, or Borel-branch iff. |

The compactness/finite-set failures are sufficient non-inclusion tests.  The
additional conclusion mismatch prevents using Hwang's weak-limit result as a
substitute for the current R7 escape statements.

## Audit decision and boundary

This fresh replay independently reproduces the published-object hash and the
two decisive printed theorem hypotheses already recorded in
`R7_HWANG_1980_PRIMARY_THEOREM_COMPARISON_20260914.md`.  It also checks that
the present manuscript's Hwang paragraph remains accurate after the
two-sided Borel sign-ratio extension: it says only ``finite''/``compact''
minimum hypotheses, ordinary weak limits, and absence of an escape-coordinate
TV conclusion.  No source text supports a stronger statement about all
noncompact Laplace results.

Accordingly the comparator status is **non-including**, not `subsumed` and
not a positive originality result.  The direct-comparator gate remains open
for a readable theorem that jointly permits a noncompact minimum fibre,
coercivity deterioration at infinity, and a normalized escape law.  R7
remains `priority_unverified`.
