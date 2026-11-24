# R4 direct permanently-degenerate comparator rerun

Status: **`priority_unverified`**.  This dated rerun follows the R4
earliest-priority gate in the Q2 delivery contract.  It tests whether a
readable primary source already proves a parameter-uniform *positive real
Laplace* result for several minima that are already degenerate at nonzero
separation.  It neither asserts a literature-wide absence result nor changes
the R4 priority status.

## Exact falsifier specification

The theorem under test is the R4 scalar family in
`manuscript/r4_coalescing_contact/main.tex` and its proof records
`R4_COALESCING_CONTACT_ANALYTIC_EVIDENCE_20260914.md` and
`R4_COALESCING_CONTACT_T3_EVIDENCE_20260914.md`:

```text
E(eps,tau) = integral_R rho(x)
  exp(-x^(2m) (x-tau)^(2n)/(2 eps^2)) dx,
delta = eps^(1/(m+n)),       tau = delta lambda,
```

where `m,n >= 1`, `rho` is bounded and continuous, and `rho(0)>0`.  For
`m>1` or `n>1`, both zeroes are degenerate for each `tau>0`.  A direct
comparator must have theorem text supplying all of the following, or be
demonstrably reducible to them:

| Key | Required feature |
| --- | --- |
| P | A varying-parameter positive real Laplace integral with at least two minima that remain degenerate before collision. |
| U | A stated uniform parameter region through their coalescence. |
| N | A normalized-law conclusion, preferably in total variation or a stated comparably strong metric. |
| S | A separated-coalescing conclusion sufficient to compare R4 M1/T3. |

The threshold deliberately excludes a fixed complex contour theorem, a
simple-saddle coalescence theorem, and a normalized single nondegenerate-mode
Laplace theorem.  Each remains relevant prior methodology, but none alone
settles the exact R4 priority question.

## Fresh search recovery facts

On 2026-09-14 the following API searches were made without a retry loop:

```text
OpenAlex: "uniform asymptotic Laplace integrals degenerate minima coalescing"
OpenAlex: "coalescing degenerate saddles Laplace uniform asymptotic"
Crossref: "uniform Laplace integral coalescing degenerate minima"
```

The retained responses and SHA-256 digests are:

| Service/query | Retained response | SHA-256 | Outcome |
| --- | --- | --- | --- |
| OpenAlex uniform real-Laplace query | `/tmp/r4_priority_openalex_uniform_deg.json` | `5f30247daaad483c401807f936b235f2529be251b25421cb8f470706d3a4a7db` | Results were dominated by unrelated applications and an Exact-WKB article. |
| OpenAlex coalescing-degenerate query | `/tmp/r4_priority_openalex_coalescing_deg.json` | `b1366500fe0fdccb779b1d58cf0bf6e322dc861b8c368612c06bc0ed971162bc` | Results were dominated by astrophysical coalescence and WKB work. |
| Crossref uniform query | `/tmp/r4_priority_crossref_uniform_deg.json` | `5a50c7dee97988d4aa1c05f9cd37f8c2f907a32aae77a2c1ae8cea780e5d31cc` | Most hits concern Laplace transforms or degenerate PDEs; no direct theorem text was identified. |

The arXiv API follow-up for `all:"degenerate saddle"` returned HTTP 429 on
the first request, so it is not treated as evidence.  This is a retrieval
fact only.

## Read primary lexical false positive

T. Misumi and C. Pazarbasi, *Exact WKB in all sectors I: Potentials with
degenerate saddles*, arXiv:2410.09511v3 (2025), subsequently published as
JHEP 04 (2025) 100, DOI `10.1007/JHEP04(2025)100`, was recovered from
`https://arxiv.org/pdf/2410.09511`.

* The recovered PDF has 63 pages and SHA-256
  `2227dfa6469ffd2cca470344bcc24314bcc01ccf000e079cc34211d48b4005a3`.
  The extracted text is `/tmp/r4_priority_exact_wkb.txt`.
* The abstract and printed pp. 1--3 were read.  The abstract defines the
  object as exact-WKB analysis of one-dimensional quantum systems, exact
  quantization conditions, quantum actions, Stokes automorphisms, and median
  resummation.  On printed pp. 1--3 the setup explicitly complexifies the
  coordinate plane, introduces the classical relation
  `p^2=2(E-V(x))`, and constructs WKB waves from a Riccati equation and a
  Stokes graph.
* Consequently it has no positive real density of the displayed R4 form, no
  normalizing integral defining a probability law, and no theorem on TV
  convergence of such laws in the pages checked.  Its saddle terminology is
  a lexical match, not a theorem-level match for P, U, N, or S.

This source must not be cited as a direct R4 comparator.  It does show why a
title-only search for “degenerate saddles” is unsafe: the mathematical object
and conclusion differ before any scaling comparison can begin.

## Closest previously recovered primary boundaries rechecked

The rerun also rechecked the theorem/page locators of the closest valid
boundaries, rather than treating a search gap as a positive result.

| Source and read locator | P | U | N | S | Decision |
| --- | --- | --- | --- | --- | --- |
| Bennett--Howls--Nemes--Olde Daalhuis (2018), printed pp. 2147--2150, equations (9)--(12) | fixed analytic complex phase permits arbitrary-order adjacent saddles | no moving separation parameter in checked theorem | no normalized positive law | no R4 separated-path statement | Permanently degenerate fixed-phase machinery is prior art, but the theorem is not direct. |
| Bleistein (1968), printed pp. 535, 540--541, (2.3), (2.28), (2.35) | separated stationary points are explicitly simple | uniform coalescence under its analytic contour hypotheses | no normalized law | no R4 M1/T3 | General R4 with `m>1` or `n>1` violates the separated-point hypothesis. |
| Berglund--Gentz (2010), Theorems 3.2, 4.2, 4.4 on printed pp. 13--25 | nonquadratic gate geometry, not the R4 evidence integral | sharp pitchfork crossover | capacity/exit-time, not normalized static law | different matching functional | Uniform nonquadratic crossover is prior methodology, not a direct R4 theorem. |
| Helin--Kretschmann (2022), Assumptions 3.1--3.3 and Theorem 3.4, printed p. 6; Theorem 5.3, pp. 18--19 | requires a unique global positive-definite minimizer | parameter theorem keeps that condition | TV to a Gaussian approximation | no R4 M1/T3 | It excludes R4's two minima for `tau>0` and fused degenerate minimum at `tau=0`. |

Hashes and full recovery provenance for these sources are retained in
`R4_PERMANENTLY_DEGENERATE_COALESCENCE_SOURCE_AUDIT_20260914.md`,
`R4_COALESCING_CONTACT_PRIMARY_COMPARATOR_20260914.md`,
`R4_BERGLUND_GENTZ_PRIMARY_COMPARATOR_20260914.md`, and
`R4_HK_PRIMARY_TEXT_RETRIEVAL_BOUNDARY_20260914.md`.

## Falsification outcome and next admissible action

This rerun recovered **no primary theorem text satisfying P+U+N+S**.  The
negative outcome is limited to the listed searches and checked pages.  It is
not an absence proof and does not license `first`, `novel`, `highly
original`, or `submission_ready` language.  R4 remains
**`priority_unverified`**.

The next admissible priority action is a source-specific recovery of a
theorem with a positive real Laplace integral and a genuine moving-degenerate
multi-minimum parameter.  Before any R4 status change, its theorem pages
must be preserved with a hash and compared against P/U/N/S, including the
bounded-continuous amplitude scope and the separated-coalescing regime.
