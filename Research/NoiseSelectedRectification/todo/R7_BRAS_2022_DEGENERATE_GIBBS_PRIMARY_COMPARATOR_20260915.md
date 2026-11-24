# R7 Bras 2022 degenerate-Gibbs primary comparator

Status: **readable author version of a published primary article checked at
theorem level; non-inclusion at the stated theorem scopes.** This is one
bounded comparison, not a priority, novelty, exhaustive-search, general
noncompact-fibre, Q2, or submission-readiness conclusion.

## R7 test

The target is the fixed Gaussian small-noise family in
`manuscript/r2_beta_phase/log_tail_main.tex`. Its likelihood zero set is the
noncompact line `N = {(x,0): x in R}`. Its normal coefficient is nonzero at
each finite point but decays along this line at infinity; in escape phases its
normalized mass has an escaped-coordinate total-variation limit.

A direct inclusion requires one displayed theorem to permit a noncompact
minimum component or escaping leading mass, normal-scale degeneration at
infinity, and a normalized escape-law conclusion. A local scaling result at a
fixed minimum does not pass this test.

## Identity and recovered text

Pierre Bras, *Convergence rates of Gibbs measures with degenerate minimum*,
**Bernoulli** 28(4) (2022), DOI
<https://doi.org/10.3150/21-BEJ1424>, is the published primary article. The
readable author version is arXiv v2, <https://arxiv.org/abs/2101.11557v2>.
OpenAlex's DOI record lists both that version and HAL `hal-03183003` alongside
the published Project Euclid location; Crossref identifies the same author,
title, DOI, and 2022 publication date.

The retrieved arXiv PDF is 25 A4 pages, begins `%PDF-1.4`, and has SHA-256:

```text
7f2e77420e86dd43feeaf0c7b7ba5d145aeb6698f1d758a655ca8f6deb5be179
```

The table labels the author-version pages actually read, rather than claiming
unread typeset-journal pagination.

## Theorem-page comparison

| arXiv v2 locator | Checked statement | R7 consequence |
| --- | --- | --- |
| pp. 1--2, abstract/introduction | The object is the normalized Gibbs density proportional to `exp(-f(x)/t)` as `t -> 0`, with a strict polynomial degenerate minimum. | Normalized small-temperature and fixed-point degeneracy are established adjacent methodology. |
| p. 5, Theorem 3 | It assumes `inf{f(x): ||x|| > delta} > 0` for every `delta>0`, a single rescaling about zero, and an integrable rescaled envelope; it concludes convergence in law of the rescaled `X_t` to density proportional to `exp(-g)`. | R7 has rate zero at arbitrarily distant `(x,0)`, so this off-ball separation premise fails literally. |
| pp. 6--7, Theorem 4 | The single-well theorem assumes `f` coercive and `argmin(f)={0}`, then gives a fixed-point higher-order scaling law; the resulting `g` is assumed coercive. | R7 has a continuum of minimizers and a noncoercive likelihood rate, so it cannot instantiate this theorem. |
| pp. 7--8, Theorems 5--6 | The multiple-well results use finitely many listed minimizers; Theorem 6 again assumes coercivity and gives a weak mixture on fixed points plus local conditional rescalings. | A finite set of points does not include R7's minimum line, and no escape-coordinate TV law appears. |
| pp. 20--21, Section 4.10 | The paper discusses a noncoercive local polynomial profile `g`, says its general noncoercive case is beyond scope, and treats a simple generic configuration. | This does not alter the preceding global coercivity and unique/finite-minimum Gibbs hypotheses. |

## Feature test and falsification

| Required R7 feature | Bras result | decision |
| --- | --- | --- |
| Noncompact zero/minimum fibre | One point in Theorem 4; finitely many points in Theorem 6. | Not supplied. |
| Coercivity degeneration only at infinity | Higher-order degeneracy is local at a fixed minimum. | Not supplied. |
| Leading mass permitted to escape | Theorem 3 has positive off-ball separation; Theorems 4/6 assume coercivity. | Not supplied. |
| Normalized probability family | Explicit Gibbs family and scaled convergence in law. | Supplied only as adjacent methodology. |
| Escaped-coordinate total variation | The checked statements give convergence in law around fixed wells. | Not supplied. |

For every `delta>0`, an R7 point `(x,0)` lies outside the ball of radius
`delta` and has rate zero. Thus R7 falsifies Theorem 3's positive off-ball
infimum and also falsifies the unique/finitely-many minimum premises of
Theorems 4 and 6. This proves non-inclusion for the statements read only.

## Replay and boundary

```sh
curl -L --fail --silent --show-error https://arxiv.org/pdf/2101.11557 \
  -o /tmp/r7_bras_2022_arxiv.pdf
file /tmp/r7_bras_2022_arxiv.pdf
sha256sum /tmp/r7_bras_2022_arxiv.pdf
pdfinfo /tmp/r7_bras_2022_arxiv.pdf
pdftotext -layout /tmp/r7_bras_2022_arxiv.pdf /tmp/r7_bras_2022_arxiv.txt
```

This closes one adjacent class, fixed finite degenerate Gibbs minima. It does
not decide whether a source treats the joint R7 configuration. R7 remains
`priority_unverified`.
