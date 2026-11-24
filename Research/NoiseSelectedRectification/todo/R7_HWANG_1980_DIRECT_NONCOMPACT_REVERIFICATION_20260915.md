# R7 Hwang 1980 direct noncompact normalized-Laplace re-verification

Status: **the closest recovered normalized-Laplace primary comparator was
re-read at theorem/page scope. Its checked statements do not instantiate the
R7 family.** This is a bounded source comparison only; it makes no novelty,
priority, exhaustive-search, or submission claim.

## R7 object tested

The tested object is the explicit fixed Gaussian family in
`manuscript/r2_beta_phase/log_tail_section.tex`:

```text
Pi_(alpha,epsilon)(dx dy) proportional to
 exp[-exp(-x^2)(1+x^2)^(2 alpha)y^2/(2 epsilon^2)] phi(x)phi(y) dx dy.
```

Its energy has the attained noncompact minimum set
`N_R7=R x {0}`. The normal curvature is positive at every finite base point
but has infimum zero along `N_R7`; in the relevant phases the original
`X`-marginal escapes and the stated conclusion is total variation only after
an escape-dependent coordinate transformation.

## Verified primary source and retrieval

Chii-Ruey Hwang, *Laplace's Method Revisited: Weak Convergence of Probability
Measures*, *The Annals of Probability* **8**(6) (1980), 1177--1182, DOI
<https://doi.org/10.1214/aop/1176994579>.

The published six-page scan was independently present at both local recovery
paths below; the byte sequences agree.

```text
/tmp/r7_hwang_recovery/euclid_download.body
/tmp/r7_hwang_fresh_20260915/hwang_1980_archive.pdf
```

Both begin `%PDF-1.3`, are 436,943-byte unencrypted six-page PDFs, and have
SHA-256
`b31a4ce8bbe48cfe628ebbf5e7e41889925b4ebb0bbddf102bed1ded07c61ecf`.
The scan was rendered and OCRed for navigation; the concatenated OCR text has
SHA-256 `a35d737a4c987023558f1be80cfd0575eebf07e7efe529598c6445d2aadb205c`.
The definitive checks were against the rendered printed pages.

One reproducible primary route is the immutable Wayback capture:

```text
https://web.archive.org/web/20240916020521id_/
https://projecteuclid.org/journalArticle/Download?urlId=10.1214%2Faop%2F1176994579&isResultClick=False
```

```sh
curl -L --fail --silent --show-error -A 'Mozilla/5.0' \
  'https://web.archive.org/web/20240916020521id_/https://projecteuclid.org/journalArticle/Download?urlId=10.1214%2Faop%2F1176994579%26isResultClick%3DFalse' \
  -o /tmp/r7_hwang_1980.pdf
file /tmp/r7_hwang_1980.pdf
sha256sum /tmp/r7_hwang_1980.pdf
pdfinfo /tmp/r7_hwang_1980.pdf
pdftoppm -f 1 -l 6 -r 160 -png /tmp/r7_hwang_1980.pdf /tmp/hwang_page
```

## Exact theorem/page comparison

| Primary locator | Checked statement | Inclusion decision for R7 |
| --- | --- | --- |
| Printed p. 1177, (1.1), (A1) | Hwang defines the normalized probability `P_theta` by exponential tilting a fixed probability `Q` with continuous energy `H`. | R7 has this broad normalized-tilt form. This common representation supplies neither tightness nor an escape law. |
| Printed p. 1178, Propositions 2.1--2.3, (A2)--(A4) | Proposition 2.1 states non-tightness when `H` has **no minimum**. Proposition 2.3 gives tightness when a positive sublevel `{H<=epsilon}` is compact. | R7 attains its minimum everywhere on `N_R7`, so Proposition 2.1 is inapplicable. Every positive R7 sublevel contains `N_R7`, so (A4)'s compact-sublevel sufficient condition fails. Neither proposition describes escape from an attained noncompact minimum set. |
| Printed p. 1179, (A5), Theorem 2.1 | With smooth `H` and continuous density `f`, the theorem assumes `N={x_1,...,x_m}` and nonzero Hessian determinants, then gives an ordinary weak limit with finite-minimum Laplace weights. | `N_R7` is a line and the tangential Hessian is zero. The finite-minimum hypothesis fails literally. |
| Printed pp. 1179--1182, Section 3 and Theorem 3.1 | The theorem assumes finitely many components, each a **compact smooth manifold**, and nonzero normal Hessian determinant; it proves ordinary weak convergence to an intrinsic-measure law on the highest-dimensional components. Its proof uses compactness plus normal positive definiteness to choose a uniform positive normal quadratic bound. | `N_R7` is noncompact and its normal curvature tends to zero along the line. The compactness and uniform-normal-control mechanism cannot be instantiated. The theorem has no escape coordinate or total-variation conclusion. |

## Boundary

Hwang is direct primary context for normalized Laplace measures and explicitly
separates a no-minimum non-tightness result from compact-sublevel tightness
and compact-minimum weak-limit theorems. At the theorem scopes checked above,
it does not cover R7's distinct case of an *attained*, noncompact minimum line
with deterioration only at infinity and an escaped-coordinate total-variation
law. This non-inclusion applies only to those displayed Hwang statements;
it says nothing about unexamined sources or possible extensions.
