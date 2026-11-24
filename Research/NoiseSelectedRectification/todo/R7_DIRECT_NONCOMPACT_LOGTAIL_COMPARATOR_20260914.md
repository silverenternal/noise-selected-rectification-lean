# R7 direct noncompact logarithmic-tail comparator screen

Status: **one close primary source recovered and read; checked theorem-level
non-inclusion; R7 priority remains unverified.** This is a bounded comparison
of displayed source statements with the stated R7 family. It neither reports
an exhaustive search nor supports a claim of firstness, originality, or
submission readiness.

## R7 target being compared

The target is the exact family in
`manuscript/r2_beta_phase/log_tail_section.tex`:

```text
a_alpha(x) = exp(-x^2/2) (1+x^2)^alpha,
F_alpha(x,y) = a_alpha(x)y,
P_{alpha,epsilon}(dx dy) proportional to
  exp(-F_alpha(x,y)^2/(2 epsilon^2)) phi(x)phi(y) dx dy.
```

Its rate has the noncompact regular zero fibre `{(x,0): x in R}`. The normal
coefficient `a_alpha(x)` is nonzero at each finite point but tends to zero as
`|x|` tends to infinity. The proof record asserts: a three-regime evidence
classification, an `epsilon log log(1/epsilon)` critical normalizer, and
total-variation limits for explicitly rescaled escaping `X` marginals. It
does not assert a general noncompact-fibre theorem.

## Recovered closest primary text

Pavel Ievlev, *Laplace Asymptotics near Stratified Minimum Sets*,
arXiv:2608.02626v1 (2026), is the closest recovered source in this screen:

- versioned abstract URL: <https://arxiv.org/abs/2608.02626v1>
- versioned PDF URL: <https://arxiv.org/pdf/2608.02626v1.pdf>
- versioned HTML URL: <https://arxiv.org/html/2608.02626v1>
- arXiv DOI-form identifier: <https://doi.org/10.48550/arXiv.2608.02626>

The source was retrieved from these versioned arXiv endpoints on 2026-09-14.
The PDF is 59 pages and has SHA-256
`5f67a4cf946c9e4f2fcdf81e80d1829e483887d69127fbdef12ec82bd0789db7`.
The HTML SHA-256 is
`9299db1dff0ad0c76b8ba5fe5c6b791ecfd1c2970755010b0f32aac96ae37347`.
The locally retained PDF and extracted text are respectively
`/tmp/ievlev_primary_20260914_v2/pdfv1.body` and
`/tmp/ievlev_primary_20260914_v2/ievlev.txt`. The broader recovery chain,
including source-archive and OAI hashes, is recorded in
`G1_IEVLEV_PRIMARY_RECOVERY_20260914.md`.

This is a preprint rather than a published journal article. The comparison
uses the recovered v1 text only and does not infer content from later
versions.

## Read source statements

| Locator in recovered v1 | Checked hypotheses or conclusion | Relevance |
| --- | --- | --- |
| PDF pp. 5--6, setup and Assumption 2.1 | `M={f=f_0}` is assumed nonempty and **compact**. The amplitude must satisfy a supplied global integrability condition, and the phase must have a positive supplied separation outside every small tube around `M`. | The global mechanism starts after compact localization; it is not an escape-at-infinity theorem. |
| PDF pp. 6--8, Assumption 2.3 | A finite `C^2` stratification, finite Borel refinement, finitely many supplied coordinate maps, measurable normal cells, and an a.e.-disjoint supplied change-of-variables formula cover the tube. | The finite normal-cell atlas is an input, not a conclusion derived from an unbounded regular fibre. |
| PDF pp. 21--22, Theorem 3.23 | Under Assumptions 2.1 and 2.3, **and assuming** every finite piece already has expansion (3.54), the theorem sums the finite scalar expansions and selects the smallest exponent. If `K_* != 0`, it concludes `I(z) ~ exp(-z f_0) z^(-Q_*) K_*`. | This is a conditional finite scalar assembly result. It has no R7-style normalized escaping marginal or TV conclusion. |
| PDF pp. 25--27, Proposition 3.31 and Example 3.32 | For a bounded model collar, Proposition 3.31 proves `I_{2,k}^{col}(z) ~ (sqrt(pi)(k-1)/(2k)) z^(-1/2) log z`; Example 3.32 displays integrable, critical-logarithmic, and joint-rescaling regimes. | This is direct evidence that a critical logarithm and phase transition are established phenomena. The collar coordinate lies in a fixed bounded interval and the result is an unnormalized scalar integral. |

The exact source text for Theorem 3.23 says the piecewise expansions are
assumed before the finite sum is taken. It must therefore not be cited as a
derivation of local expansions, a countable assembly, or a posterior law.

## Feature-by-feature inclusion test

| R7 feature | Ievlev v1 source evidence | Inclusion decision |
| --- | --- | --- |
| Fixed noncompact minimizer fibre | Setup assumes compact `M` (PDF pp. 5--6). | **Excluded by hypothesis.** The R7 line `{y=0}` is noncompact. |
| Mass escaping along an unbounded minimizer direction | Assumption 2.1 localizes outside a tube of compact `M`; the finite normal-cell cover in 2.3 is built over finite-volume compact-base pieces. | **Not supplied.** No escaping-mass theorem was read in the cited statements. |
| Deteriorating normal coercivity only as base tends to infinity | The local models use a supplied compact/finite base and supplied cell data. | **Not supplied; R7 cannot instantiate the compact-base setup.** |
| Critical logarithmic correction | Proposition 3.31 proves a `z^(-1/2) log z` term for a bounded collar, and Example 3.32 has a critical regime. | **Related context only.** It does not contain the R7 `epsilon log log(1/epsilon)` normalizer. A logarithm or a trichotomy alone is not novelty evidence. |
| Exact R7 three-regime tail parameter `alpha` | No `(1+x^2)^alpha` unbounded Gaussian-tail family occurs in the checked statements. | **Not supplied.** |
| Normalized posterior limit | Theorem 3.23 is an unnormalized scalar statement. The paper discusses normalized profiles locally, but no checked theorem states R7's globally escaping marginal law. | **Not supplied.** |
| Total-variation limit in a logarithmic escape coordinate | No such conclusion was located in the checked theorem pages. | **Not supplied.** |

The first row alone proves theorem-level non-inclusion of R7 in the checked
global theorem: its compact-minimum hypothesis fails for every member of the
R7 family. The remaining rows identify why the critical-collar result cannot
be used as a substitute: it has a bounded collar and an unnormalized scalar
conclusion.

## Boundary of this screen

This source establishes that R7 must not describe critical logarithms,
three-regime Laplace behavior, or normalized profiles as new concepts. It
does not establish that no paper proves the exact R7 Gaussian-tail escape
classification. Other already recovered sources cover compact-support
logarithmic Laplace asymptotics and a unique-mode normalized Laplace law:
`R7_LOG_TAIL_PRIMARY_TEXT_RECOVERY_20260914.md` and
`R7_NONCOMPACT_NORMALIZED_LAPLACE_COMPARATOR_20260914.md` record those
separate comparisons. Further direct noncompact small-noise and
escape-at-infinity primary-text screening is required before any priority
statement. The correct R7 status remains **`priority_unverified`**.
