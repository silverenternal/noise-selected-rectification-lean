# R7 Bolthausen 1987 compact-manifold normalized-law comparator

Status: **one additional primary theorem text read; it supplies a normalized
law on a compact maximizing manifold, but does not instantiate the R7 escape
family.** This is a bounded theorem-scope comparison. It makes no claim of
search completeness, priority, novelty, or submission readiness.

## R7 object tested

The object is the fixed Gaussian small-noise family in
`manuscript/r2_beta_phase/log_tail_section.tex` and its log-power refinement:

```text
Pi_(eta,eps)(dx dy) proportional to
  exp(-F_(eta,c)(x,y)^2/(2 eps^2)) phi(x) phi(y) dx dy,

F_(eta,c)(x,y) = exp(-x^2/2) sqrt(1+x^2)
                  [log(e+x^2)]^eta c(x)y.
```

Its likelihood-zero fibre is the noncompact line `{(x,0): x in R}`.  In the
escape phases `eta <= 1`, the exact-family result concerns normalized mass
whose tangential coordinate tends to infinity, followed by a total-variation
limit in a displayed escape coordinate.  It is not a theorem about general
noncompact fibres.

## Recovered primary text

E. Bolthausen, *Laplace Approximations for Sums of Independent Random
Vectors. Part II. Degenerate Maxima and Manifolds of Maxima*,
**Probability Theory and Related Fields** 76 (1987), 167--206,
DOI <https://doi.org/10.1007/BF00319983>.

- Direct publisher PDF:
  <https://link.springer.com/content/pdf/10.1007/BF00319983.pdf>
- Recovered PDF SHA-256:
  `cecc604bbbdf2481da0d10a9211c895d1365f143f1f602e3da6ca28aded9750b`.
- Crossref identity response SHA-256:
  `85cad872b4a209e31319ccefddf572e9aae74650470fcda94eb4d96da6a7b9c7`.
- Recovery and read date: 2026-09-14. The direct PDF is 40 PDF pages; its
  printed pp. 167--206 match the journal pagination.

The PDF was read with `pdftotext -layout`.  The source page carrying Theorem
(6.3), PDF p. 39 / printed p. 205, was separately rendered at 150 dpi.  These
are retrieval and page-location checks; the comparison below rests on the
displayed source statements.

## Statements read

| Source locator | Hypotheses/conclusion actually read | R7 relevance |
| --- | --- | --- |
| Printed pp. 167--169 (PDF pp. 1--3), equations (1.1), (1.3), (1.5)--(1.7) and surrounding text | The paper studies `Z_n=E exp(nF(S_n/n))` for iid Banach-valued random vectors. It explains that the exponentially tilted law is `dP_tilde_n/dP = exp(nF(S_n/n))/Z_n`. Its large-deviation control gives compact sets `K_a` with exponentially small complement. | This is a primary normalized tilted-probability/Laplace setting on a potentially noncompact Banach ambient space. It is not the Gaussian residual model of R7. |
| Printed pp. 173--174 (PDF pp. 7--8), Theorems (1.11) and (1.13) | Under smoothness, a unique maximizing point, and additional regularity, Theorem (1.11) gives a sharp partition-function asymptotic. Theorem (1.13) gives weak convergence of a rescaled tilted law to a probability measure on its finite-dimensional degenerate direction. | It establishes that normalized limits at degenerate maxima are prior methodology. The local limit remains centered at a finite maximizer; it contains no escape-to-infinity coordinate. |
| Printed pp. 203--205 (PDF pp. 37--39), Section 6 and Theorems (6.2)--(6.3) | Section 6 sets `M={m: F(m)-h(m)=b_F}`. Under the preceding continuity/growth hypotheses it says `M` is nonvoid and **compact**, then sketches the case where `M` is the image of a `C^1` unit circle. Theorem (6.3) says the tilted probability law of `S_n/n` converges weakly to a probability law supported by `M`, with the displayed density along that circle. | This is the closest recovered primary theorem here combining a normalized law with a manifold of degenerate maximizers. Its compact maximizing set and tight weak limit are structurally different from R7's unbounded zero fibre and escaped leading mass. |

## Scope comparison

| Required R7 feature | Bolthausen 1987, checked statement | Decision for the exact R7 family |
| --- | --- | --- |
| Noncompact minimizing/zero fibre | Section 6's manifold conclusion starts from a compact `M`; its illustrated manifold is a circle. | **Not supplied.** R7 has the line `{y=0}`, which is noncompact. |
| Normal coercivity that deteriorates only at infinity | The cited results localize near finite maximizers and use compact/exponentially-tight control. | **Not supplied.** No theorem page permits the R7 tail mechanism. |
| Normalized probability-law limit | Theorem (6.3) gives a weak limit for the tilted probability law. | **Supplied only in a compact, tight setting.** This establishes relevant methodology, not an R7 inclusion. |
| Escaping leading mass and an escape-coordinate law | The theorem's limiting measure is supported by compact `M`; the displayed conclusion is ordinary weak convergence. | **Not supplied.** There is no R7-style escape coordinate or total-variation conclusion in the checked result. |
| Exact log-power tail, reciprocal coefficient weights, or Cesaro boundary | No such model or conclusion appears in the checked statements. | **Not supplied.** |

The source and R7 are different models, so this table does not assert a
literal contradiction of every Bolthausen hypothesis after a hypothetical
reformulation.  It records the narrower, defensible point: the actual
compact-manifold theorem read does not state or directly instantiate the R7
noncompact escape classification.

## Consequence and boundary

Bolthausen 1987 is adverse context against describing normalized degenerate
manifold Laplace limits as a new concept. It also gives a useful positive
search discriminator: a source relevant to R7 must go beyond compact/tight
maximizer localization and state an escaping normalized law or an equivalent
noncompact conclusion.

This one source neither subsumes R7 nor proves that no source does. It does
not alter the manuscript, the execution ledger, or a publication claim. The
appropriate R7 status remains **`priority_unverified`**.

## Reproduction commands

```sh
curl -L --fail --silent --show-error \
  'https://link.springer.com/content/pdf/10.1007/BF00319983.pdf' \
  -o /tmp/r7_bolthausen_1987.pdf
sha256sum /tmp/r7_bolthausen_1987.pdf
pdfinfo /tmp/r7_bolthausen_1987.pdf
pdftotext -layout /tmp/r7_bolthausen_1987.pdf - | less
```

The expected PDF SHA-256 is the value recorded above. The checked locators are
printed pp. 167--174 and 203--205.
