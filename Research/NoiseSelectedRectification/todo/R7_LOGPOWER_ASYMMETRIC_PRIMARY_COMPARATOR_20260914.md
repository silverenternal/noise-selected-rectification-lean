# R7 log-power asymmetric-coefficient primary comparator record (2026-09-14)

Status: **two readable primary texts compared at theorem scope; no priority
claim.** This is a bounded source record for the exact R7 proposition. It
does not assert that the comparison is exhaustive, that no covering theorem
exists, or that R7 is ready for submission.

## Exact R7 proposition tested

The tested statement is Proposition 6 in
`manuscript/r2_beta_phase/log_tail_logpower_asymmetric_coefficient_extension.tex`:

```text
F_(eta,c)(x,y) = exp(-x^2/2) sqrt(1+x^2) [log(e+x^2)]^eta c(x)y,
```

under independent standard Gaussian `X,Y`, fixed `eta in R`, and a fixed
Borel coefficient bounded above and below by positive constants with positive
one-sided limits `c(x) -> c_s` as `x -> s infinity`.  Its conclusion is:

* for `eta < 1` and `eta = 1`, an exact divergent normalizer scale and a
  joint total-variation limit of `(sgn X, H_eta(X^2)/H_eta(T_L),
  F_(eta,c)(X,Y)/epsilon)`;
* escaped sign weights `c_s^(-1)/(c_+^(-1)+c_-^(-1))`; and
* for `eta > 1`, an exact finite evidence constant and a joint
  total-variation law in `(X,F_(eta,c)(X,Y)/epsilon)`.

The zero set is the noncompact line `{(x,0): x in R}`.  The normal derivative
is nonzero at each finite point and degenerates only as `|x| -> infinity`.
This is an exact-family theorem, not a theorem about arbitrary noncompact
minimum sets or arbitrary slowly varying factors.

## Readable primary text 1: compact stratified Laplace asymptotics

Pavel Ievlev, *Laplace Asymptotics near Stratified Minimum Sets*,
arXiv:2608.02626v1 (2026), is a readable versioned primary preprint:

* PDF: <https://arxiv.org/pdf/2608.02626v1.pdf>
* retained PDF: `/tmp/ievlev_primary_20260914_v2/pdfv1.body`
* SHA-256: `5f67a4cf946c9e4f2fcdf81e80d1829e483887d69127fbdef12ec82bd0789db7`
* PDF length: 59 pages.

The following text was re-read from the retained PDF extraction on 2026-09-14.

| locator | exact checked content | comparison consequence |
| --- | --- | --- |
| PDF p. 5, setup before Assumption 2.1 | The minimum set `M={f=f_0}` is explicitly assumed nonempty and **compact**. | R7's zero line is noncompact, so this global hypothesis fails literally. |
| PDF pp. 6--8, Assumptions 2.1 and 2.3 | Global separation is required outside every tube around that compact `M`; the construction uses a finite stratification, finite Borel base refinement, and finitely many supplied coordinate/cell maps. | These hypotheses do not provide an escape-at-infinity localization or countably/unboundedly assembled normal cells. |
| PDF pp. 21--22, Theorem 3.23 | Given Assumptions 2.1 and 2.3 **and already supplied** finite-piece expansions (3.54), the theorem selects the least finite exponent and sums its scalar coefficients. | It does not derive R7's log-power asymptotic, normalized law, adaptive coordinate, or total-variation convergence. |
| PDF pp. 25--27, Proposition 3.31 and Example 3.32 | A bounded collar has a critical `z^(-1/2) log z` scalar asymptotic and a three-regime frontier example. | Critical logarithms and phase transitions are established phenomena; this bounded, unnormalised model does not contain R7's `log log` escape law or asymmetric Borel coefficient. |

The compactness failure is a theorem-level non-inclusion result for the
displayed Ievlev theorem. It does not preclude a separate extension or another
source from covering R7.

## Readable primary text 2: logarithmic-coordinate slow variation

David Drasin, *Tauberian Theorems and Slowly Varying Functions*,
Transactions of the American Mathematical Society **133** (1968), 333--356,
DOI <https://doi.org/10.1090/S0002-9947-1968-0226017-4>:

* primary PDF: <https://www.ams.org/journals/tran/1968-133-02/S0002-9947-1968-0226017-4/S0002-9947-1968-0226017-4.pdf>
* retained PDF: `/tmp/r7_drasin_1968_tauberian_slow.pdf`
* SHA-256: `ed122aa1575dbf49d95b71c1f1c27dbec291dd599bce8a753948ea01f44db7e4`
* PDF length: 24 pages.

The read theorem text is printed pp. 335 and 348--349. Theorem 1 converts an
asymptotic relation for a one-dimensional convolution `g=k*f` into an
exponential factor times a translation-slowly-varying scalar function under
its positive-kernel hypotheses. Theorem 4 is a converse under a scalar
representation, and Lemma 10 (p. 349) gives uniformity of
`psi(x+a)/psi(x) -> 1` for bounded shifts `a`.

This is direct primary context for the logarithmic-coordinate mechanism used
in R7. It contains none of the R7 model or conclusion: no two-variable
Gaussian likelihood, noncompact zero fibre, normal scale degenerating at
infinity, Borel normal multiplier, exact reciprocal tail weights, normalized
law, or total-variation convergence. Therefore it cannot instantiate the R7
proposition by its displayed hypotheses and conclusion. It also means that a
claim to originate the generic slow-variation mechanism would be false.

## Direct feature test

| required R7 feature | Ievlev v1 | Drasin 1968 |
| --- | --- | --- |
| noncompact zero fibre with mass escaping to infinity | compact `M` excludes it | no minimum-set or probability model |
| log-power Gaussian normal coefficient | no such family | scalar convolution only |
| fixed bounded Borel `c` with distinct tail limits | no displayed theorem | no normal coefficient or sign law |
| exact `eta<1`, `eta=1`, `eta>1` evidence phases | bounded collar has a different scalar three-regime example | absent |
| reciprocal asymmetric sign weights | absent | absent |
| normalized adaptive-coordinate joint TV limit | absent | absent |

This establishes only the non-inclusion of these **read** source statements.
It is not a non-inclusion result for their possible corollaries, later
versions, surrounding literature, or all Laplace asymptotics.

## Bounded discovery replay

On 2026-09-14, the following metadata requests were executed with a 45-second
limit and retained locally:

```sh
curl -L --retry 2 --connect-timeout 15 --max-time 45 \\
  'https://api.openalex.org/works?search=Laplace%20asymptotics%20noncompact%20minima%20infinity&per-page=20' \\
  -o /tmp/r7_prior_openalex_noncompact.json
curl -L --retry 2 --connect-timeout 15 --max-time 45 \\
  'https://api.openalex.org/works?search=Laplace%20method%20degenerate%20minimum%20logarithmic&per-page=20' \\
  -o /tmp/r7_prior_openalex_degenerate.json
curl -L --retry 2 --connect-timeout 15 --max-time 45 \\
  'https://api.crossref.org/works?query.bibliographic=Laplace%20asymptotics%20noncompact%20minimum%20infinity&rows=20' \\
  -o /tmp/r7_prior_crossref_noncompact.json
```

All three returned HTTP 200, but the first and third lists were dominated by
unrelated infinity-Laplace/PDE and transform records. The second returned a
generic probability-measure Laplace-method record but no retrieved theorem
text that covers the R7 package. Metadata search results are candidate
locators only. No further readable direct primary theorem was recovered in
this bounded replay.

## Disposition

The exact R7 theorem has a conventional proof and independent proof audit in
`R7_LOGPOWER_ASYMMETRIC_COEFFICIENT_{EVIDENCE,AUDIT}_20260914.md`. The present
primary-source comparison improves its local source record, but it does not
validate originality, firstness, Q2 fit, or submission readiness. Its correct
priority state remains **`priority_unverified`**.
