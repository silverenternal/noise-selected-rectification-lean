# R7 Hwang (1980) primary theorem-page comparison (2026-09-14)

Status: **readable primary text recovered and the relevant theorem pages
checked.** This is a bounded hypothesis/conclusion comparison. It does not
establish priority, novelty, an exhaustive literature screen, a general
noncompact theorem, Q2 fitness, or submission readiness.

## Comparison object and decision rule

The R7 object is the exact two-dimensional Gaussian small-noise family in
`manuscript/r2_beta_phase/log_tail_main.tex`. Its likelihood zero/minimum
fibre is

```text
{(x, 0) : x in R}.
```

In its escape phases, normal coercivity is positive at each finite base point
but tends to zero as `|x| -> infinity`; the leading normalized mass escapes.
The resulting claims include exact evidence scales and, after an
escape-dependent coordinate change, total-variation limits.

A Hwang statement directly includes this object only if its displayed
hypotheses and conclusion collectively permit a noncompact minimum fibre (or
escaping leading mass), loss of normal coercivity at infinity, and the stated
normalized escape-law conclusion. A compact-minimum weak-convergence theorem
does not pass that test.

## Recovered primary text and identity check

The source is Chii-Ruey Hwang, *Laplace's Method Revisited: Weak Convergence
of Probability Measures*, *The Annals of Probability* **8**(6) (1980),
1177--1182, DOI
<https://doi.org/10.1214/aop/1176994579>.

The formally published Project Euclid download endpoint returned the article
when requested as a PDF with its article referer:

```sh
mkdir -p /tmp/r7_hwang_recovery
curl -L --silent --show-error \
  -D /tmp/r7_hwang_recovery/euclid_download.headers \
  -H 'Accept: application/pdf' \
  -H 'Referer: https://projecteuclid.org/euclid.aop/1176994579' \
  -A 'Mozilla/5.0 (X11; Linux x86_64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/130 Safari/537.36' \
  'https://projecteuclid.org/journalArticle/Download?urlId=10.1214%2Faop%2F1176994579&isResultClick=False' \
  -o /tmp/r7_hwang_recovery/hwang_1980.pdf
head -c 16 /tmp/r7_hwang_recovery/hwang_1980.pdf | xxd
sha256sum /tmp/r7_hwang_recovery/hwang_1980.pdf
file /tmp/r7_hwang_recovery/hwang_1980.pdf
pdfinfo /tmp/r7_hwang_recovery/hwang_1980.pdf
pdftoppm -png -r 160 /tmp/r7_hwang_recovery/hwang_1980.pdf \
  /tmp/r7_hwang_recovery/page
```

The retained response was a 436,943-byte `application/pdf` object, whose
first bytes are `%PDF-1.3` and whose SHA-256 is

```text
b31a4ce8bbe48cfe628ebbf5e7e41889925b4ebb0bbddf102bed1ded07c61ecf
```

`file` identifies it as a six-page PDF document and `pdfinfo` reports six
pages, no encryption, and printed page images 1177--1182. The rendered first
page identifies the title, author, journal, volume/issue, and printed span;
pages 1178--1182 were read for the propositions and Theorems 2.1 and 3.1.
This successful replay supersedes only the source-retrieval limitation in
`R7_HWANG_1980_PRIMARY_RETRIEVAL_BOUNDARY_20260914.md`; that earlier record
remains an accurate account of its unsuccessful routes.

## Theorem pages read

| primary locator read | stated content | R7 comparison |
| --- | --- | --- |
| Printed p. 1177, equation (1.1), assumption (A1) | Hwang fixes a probability measure `Q` on `R^n`, a continuous energy `H`, and studies `P_theta` with density proportional to `exp(-H/theta)` relative to `Q`. Assumption (A1) requires `Q{H<a}>0` whenever `a>inf H`. | R7 can be written as such a normalized tilt of its Gaussian base law with an energy proportional to its squared displayed residual. This common normalized-Laplace form alone supplies no conclusion about escape. |
| Printed p. 1178, Proposition 2.1, Corollary 2.1, Propositions 2.2--2.3, assumptions (A2)--(A4) | After normalizing `min H=0`, `N={H=0}`. Proposition 2.1 says that if `H` has no minimum then `P_theta` is not tight. Corollary 2.1 says that any weak limit concentrates on `N`; Proposition 2.2 gives a uniform-on-`N` conclusion when `Q(N)>0`; and Proposition 2.3 gives tightness under (A4), namely that some sublevel set `{H<=epsilon}` is compact. | R7 has a minimum, so Proposition 2.1 does not apply. Its zero fibre is noncompact, and every positive R7 energy sublevel contains that fibre; hence the compact-sublevel premise (A4) fails. The conditional weak-limit statement in Corollary 2.1 does not furnish a weak limit or an escape-coordinate law. |
| Printed p. 1179, assumption (A5), Theorem 2.1 | Under `H in C^3(R^n)` and a continuous Lebesgue density `f` for `Q`, Theorem 2.1 assumes that `N={x_1,...,x_m}` is finite, each `det H''(x_i)` is nonzero, and some `f(x_k)>0`. It gives the weak-limit weights proportional to `f(x_i)(det H''(x_i))^(-1/2)`. | R7's `N` is a continuum, rather than a finite set, so this theorem's displayed finite-minimum hypothesis fails. Its conclusion is a weak probability limit on fixed points, not an evidence asymptotic or total-variation limit after an unbounded escape transformation. |
| Printed pp. 1179--1182, Section 3, Theorem 3.1 and proof | Theorem 3.1 assumes (A1)--(A5), that `N` has finitely many components and **each component is a compact smooth manifold**, that `f` is not identically zero on the highest-dimensional components, and that the displayed normal Hessian determinant is nonzero at all points of `N`. It proves weak convergence to a probability concentrated on the highest-dimensional compact components, with density proportional to `f(u)(det(d^2H/dt^2)(u))^(-1/2)` with respect to their intrinsic measure. The proof explicitly uses compactness to obtain a uniform positive normal quadratic bound. | R7's sole minimum component is the noncompact line `{(x,0):x in R}`. Its normal curvature/coercivity decays to zero along that line, so the compactness-based uniform normal bound used in the checked proof is unavailable. The displayed result has neither an escaping parameterization nor a total-variation conclusion. It therefore does not directly instantiate the exact R7 family. |

## Bounded inclusion result

The recovered article is established primary context for normalized Laplace
probability measures, weak limits at finite nondegenerate minima, and compact
smooth minimum manifolds. At the checked theorem scopes it does not directly
instantiate R7:

| required R7 feature | checked Hwang text | decision |
| --- | --- | --- |
| noncompact minimum fibre | Theorem 2.1 requires finitely many minima; Theorem 3.1 requires every component compact. | not supplied |
| normal coercivity allowed to decay to zero along the fibre at infinity | Theorem 3.1 proof uses compactness to obtain a uniform positive normal quadratic bound. | not supplied |
| escaping leading mass | Proposition 2.3 instead supplies a compact-sublevel sufficient condition for tightness; no escape coordinate is stated. | not supplied |
| normalized probability escape law | The stated conclusions are ordinary weak limits supported on `N`. | not supplied |
| total variation in an escape coordinate | No such conclusion is stated. | not supplied |

This is a non-inclusion result for the printed statements and proof scope just
read. It does not decide whether another source, an unexamined cited result,
or a generalization covers R7. The R7 route consequently remains
`priority_unverified`.
