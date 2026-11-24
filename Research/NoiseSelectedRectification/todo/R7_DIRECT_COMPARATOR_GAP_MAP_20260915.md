# R7 direct-comparator gap map

Date: 2026-09-15

Status: **open direct-source gate.**  This is a theorem-scope map for the
active eighteen-page R7 source.  It records finite non-inclusion results and
one targeted recovery route.  It does not establish exhaustiveness,
originality, priority, Q2 fit, or submission readiness.

## Object being compared

The active source is `manuscript/r2_beta_phase/log_tail_main.tex` and its ten
direct inputs.  Its common physical mechanism is an exponentially tilted
Gaussian probability law whose rate has an attained, noncompact zero fibre
and whose transverse coefficient loses coercivity only as the base coordinate
tends to infinity.  The base family is

```text
F_alpha(x,y) = exp(-x^2/2) (1+x^2)^alpha y,
Pi_(alpha,epsilon)(dx dy) proportional to
  exp(-F_alpha(x,y)^2/(2 epsilon^2)) phi(x) phi(y) dx dy.
```

The current fixed-codimension extension has `X in R`, `Y in R^d`, fixed
`d >= 1`, and

```text
F(x,y) = exp(-x^2/(2d)) A_s(|x|) y,
```

where the Borel matrices `A_s` have uniform upper and lower singular bounds.
Neither family is asserted to be a general noncompact-fibre theorem.

For a source to be a direct theorem-level inclusion candidate for the central
R7 mechanism, the read theorem must jointly provide the following features:

| label | necessary feature |
| --- | --- |
| P | a normalized small-noise, Laplace, or Gibbs probability law |
| U | an attained noncompact minimum/zero fibre, or leading mass allowed to escape along one |
| N | transverse coercivity that may deteriorate along that fibre at infinity |
| S | an escaped-coordinate distributional conclusion; total variation is needed to subsume R7's strongest joint-law claims |

P/U/N/S is an intake filter, not a claim that a source passing it proves every
R7 refinement.

## Exact R7 conclusion components

| active conclusion component | source location | conclusion strength that a comparator would need to address |
| --- | --- | --- |
| Three-regime scalar classification | `log_tail_section.tex`, Theorem `thm:log-tail` | exact evidence scales for `alpha > 1/2`, `alpha = 1/2`, and `alpha < 1/2`, plus the stated escaping marginal / total-variation laws |
| Supercritical microscopic law and bounded Borel normal-coefficient reweighting | `log_tail_supercritical_microscopic_extension.tex`; `log_tail_bounded_coefficient_stability_extension.tex` | a normalized escaping probability law with a transverse residual coordinate, not only a scalar integral |
| Critical one-sided-tail sign bias and log-power refinements | `log_tail_critical_asymmetric_tails_extension.tex`; log-power inputs | branch-sensitive escaped-coordinate/sign limits in the stated Borel coefficient classes |
| Two-sided reciprocal cumulative-mass sign criterion | `log_tail_two_sided_sign_ratio_criterion_extension.tex` | an iff for sign convergence of the stated noise-indexed family, rather than a sufficient regular-variation condition for one fixed measure |
| Fixed-codimension and anisotropic extensions | `log_tail_codimension_two_escape_extension.tex`; `log_tail_anisotropic_fixed_codimension_extension.tex` | fixed finite-dimensional normal fibres, determinant-weighted cumulative escape coordinate, and joint TV with `F/epsilon` |

The last row is the strongest active conclusion.  A source proving only scalar
normalizers, ordinary weak limits, a fixed-sector tail ratio, or a compact
manifold formula cannot directly subsume that row.

## Checked comparator coverage

| checked theorem class | primary theorem scope checked | P/U/N/S coverage | exact boundary for R7 |
| --- | --- | --- | --- |
| Hwang 1980 normalized Laplace probability laws | Propositions 2.1--2.3, Theorem 2.1, and Theorem 3.1; printed pp. 1178--1182 | P yes; U/N/S no | Hwang is the closest recovered normalized-Laplace theorem class.  Its non-tightness proposition is for *no attained minimum*; its manifold theorem requires finitely many compact minimum components and ordinary weak convergence.  It does not cover an attained noncompact line with decay of normal curvature only at infinity. |
| Leger--Vialard 2023 geometric Laplace formula | Assumption 3.1 and Theorems 3.1/4.1; printed pp. 18--20 and 26--28 | U only at a uniformly controlled graph; P/N/S no | The source permits a graph-like zero manifold but requires one global normal quadratic lower bound and an exterior gap, or a unique uniformly nondegenerate point. These conditions exclude R7's tail loss; its conclusion is an unnormalized integral expansion and compact-test distributional convergence. |
| Hasenpflug--Rudolf--Sprungk 2023 concentrating-measure rates | Assumption 3.1 and Theorems 3.6/3.8; printed pp. 6--9 | P yes; U/N/S no | It is a normalized probability law but requires a finite union of compact minimizer manifolds and a fixed tube-complement positive-energy condition. R7 fails (M) and (T); its pointwise finite-base normal Hessian does not repair either failure. The conclusion is Wasserstein convergence, not escape-coordinate TV. |
| Bolthausen 1987 degenerate maxima/manifolds | Theorems (6.2)--(6.3), printed pp. 203--205 | P yes; U/N/S no | Compact maximizing set and weak compactly supported limit; no escape coordinate or TV law. |
| Piterbarg--Fatalov 1995 and Fatalov 2017 Gaussian Laplace formulae | Piterbarg--Fatalov Theorems 3.3--3.4; Fatalov Condition B.2, Theorem 3, Lemma 5 | P no for the displayed scalar formulae; U/N/S no | The minimum manifolds are compact and conclusions are scalar asymptotics. |
| Richter 1985 Gaussian moving-set escape | Theorems 1--3, printed pp. 257--266 | U adjacent; P/N/S no | Prescribed moving events under a fixed Gaussian measure are not a normalized posterior with a fixed flat zero fibre. |
| Bras 2022 and Freire--Vargas 2018 normalized Gibbs/equilibrium laws | Bras Theorems 3--6; Freire--Vargas Theorem 1 and tightness proof | P yes; U/N/S no or adjacent | Fixed/finitely many wells and coercivity in Bras; noncompact symbolic state space but tightness in Freire--Vargas.  Neither supplies continuous normal geometry or escape-coordinate TV. |
| Hult--Lindskog 2006 tail-measure regular variation and Drasin 1968 Tauberian theory | Hult--Lindskog Theorem 3.1; Drasin Theorems 1 and 4 and Lemma 10 | only partial S-context; P/U/N no for R7 | They give normalized fixed-measure tail convergence or scalar transform mechanisms.  They do not state arbitrary Borel branch masses of a noise-indexed Gaussian posterior, nor the R7 normal geometry. |

The theorem pages, primary PDF hashes, and independent checks behind these
rows are respectively recorded in
`R7_HWANG_1980_DIRECT_NONCOMPACT_REVERIFICATION_20260915.md`,
`R7_GEOMETRIC_LAPLACE_PRIMARY_COMPARATOR_AUDIT_20260915.md`,
`R7_GEOMETRIC_LAPLACE_INDEPENDENT_AUDIT_20260915.md`,
`R7_WASSERSTEIN_CONCENTRATING_PRIMARY_COMPARATOR_AUDIT_20260915.md`,
`R7_WASSERSTEIN_CONCENTRATING_INDEPENDENT_AUDIT_20260915.md`,
`R7_CODIMENSION_TWO_BROAD_PRIMARY_SOURCE_BOUNDARY_20260915.md`,
`R7_RICHTER_1985_ESCAPE_TO_INFINITY_GAUSSIAN_PRIMARY_COMPARATOR_20260914.md`,
`R7_BRAS_2022_DEGENERATE_GIBBS_PRIMARY_COMPARATOR_20260915.md`,
`R7_FREIRE_VARGAS_2018_NONCOMPACT_GIBBS_TIGHTNESS_COMPARATOR_20260915.md`,
and `R7_TWO_SIDED_SIGN_RATIO_PRIMARY_COMPARISON_20260915.md`.

These are finite checked non-inclusions.  In particular, they do not show
that no later extension of normalized Laplace theory meets P/U/N/S.

## Closest unresolved source class and retrieval route

The next source class is deliberately narrow: **theorem-level extensions or
applications citing Hwang's 1980 normalized-Laplace probability result that
relax its compact-sublevel, finite-minimum, or compact-minimum-manifold
assumptions.**  It is closer than generic ``noncompact Laplace'' or
``escape-of-mass Gibbs'' searches because it starts with the same normalized
exponential-tilt object and the precise compactness/non-tightness boundary
that R7 crosses.

Use Hwang's DOI `10.1214/aop/1176994579` as the graph seed.  One concrete,
reproducible discovery request is:

```sh
curl -L --fail --silent --show-error \
  'https://api.semanticscholar.org/graph/v1/paper/DOI:10.1214%2Faop%2F1176994579/citations?fields=title,abstract,year,authors,externalIds,openAccessPdf,publicationTypes&limit=1000' \
  -o /tmp/r7_hwang_1980_citations_20260915.json
sha256sum /tmp/r7_hwang_1980_citations_20260915.json
```

The request was replayed successfully on 2026-09-15: it returned 197 citation
records, 297034 bytes, with SHA-256
`ba958d93d5982772ff18eb2fb89cdd416bc71be6213ce406ced06249c23dabe0`.
Title-level triage re-identified Bras 2022, which is already read and bounded
above; it did not promote any other record to theorem evidence.  The graph
response is discovery metadata only.  Retain a cited item for
primary-text recovery only when its title/abstract or bibliographic context
signals a normalized probability/Laplace measure and relaxation of a
compactness, tightness, minimizer-set, or minimizer-manifold hypothesis.
For every retained item, obtain an immutable publisher, repository, or author
PDF; record its SHA-256 and printed theorem pages; then fill P/U/N/S from the
actual displayed hypotheses and conclusion.  A later source can be called a
direct comparator only after this theorem-page check, not from its citation
edge or metadata.

## Falsification and retirement rule

This Hwang-citation route is **retired** once its recovered candidates have
all been read at theorem scope and each fails at least one of P/U/N/S, with
the primary PDF locator, hash, pages, and failure feature recorded.  A route
is **falsified as a direct-subsumption route** immediately when the cited
theorem retains any of the following exclusions: no attained noncompact
minimum fibre, a uniform/coercive normal lower bound excluding R7's tail
loss, only scalar or ordinary tight weak convergence, or no normalized
probability object.

Conversely, one recovered theorem passing P/U/N/S does not prove priority or
non-priority.  It triggers a component-by-component comparison against the
five rows above, including the exact coefficient class, normalizer scale,
escape coordinate, and mode of convergence.  Only an explicit theorem-level
inclusion or separation may update the relevant comparison statement.  Until
then the R7 priority status remains **`priority_unverified`**.
