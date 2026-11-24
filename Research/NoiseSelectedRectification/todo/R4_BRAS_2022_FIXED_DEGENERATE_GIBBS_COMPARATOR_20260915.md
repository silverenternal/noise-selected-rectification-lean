# R4 Bras (2022) fixed degenerate-Gibbs comparator

Status: **read primary theorem text; adjacent normalized-law comparator only;
`priority_unverified`.**  This record reuses the independently retained
author-version theorem pages already recovered for the project.  It tests the
closest readable fixed-parameter normalized-Gibbs result returned by the
2026-09-15 direct R4 search.  It neither asserts an exhaustive literature
screen nor draws a priority conclusion.

## R4 test

For integers `m,n >= 1`, bounded continuous `rho >= 0` with `rho(0)>0`, the
active R4 theorem concerns

```text
E(eps,tau) = integral_R rho(x)
  exp(-x^(2m) (x-tau)^(2n)/(2 eps^2)) dx,
delta = eps^(1/(m+n)), tau = delta lambda.
```

At every `tau>0`, the two minima `0,tau` remain degenerate when `m>1` or
`n>1`; they fuse when `tau -> 0`.  A direct comparator would need all four
properties:

| Key | Required R4 feature |
| --- | --- |
| P | Positive real Gibbs/Laplace family with multiple minima already degenerate at nonzero separation. |
| U | A stated parameter-uniform region through their collision. |
| N | A normalized-law limit in TV, Hellinger, or another explicitly comparable metric. |
| S | A separated/coalescing matching conclusion that covers the M1/T3 regime. |

## Read primary source

Pierre Bras, *Convergence rates of Gibbs measures with degenerate minimum*,
**Bernoulli** 28(4) (2022), 2550--2577, DOI
[`10.3150/21-BEJ1424`](https://doi.org/10.3150/21-BEJ1424), is a published
primary source.  Its readable author version is arXiv v2
[`2101.11557v2`](https://arxiv.org/abs/2101.11557v2); the retained 25-page
PDF has SHA-256

```text
7f2e77420e86dd43feeaf0c7b7ba5d145aeb6698f1d758a655ca8f6deb5be179.
```

The theorem pages were previously recovered independently in
`R7_BRAS_2022_DEGENERATE_GIBBS_PRIMARY_COMPARATOR_20260915.md` and its
independent source audit.  This R4 reading uses pp. 5--8, Theorems 3--6:

| Locator | Checked hypotheses and conclusion | P/U/N/S consequence |
| --- | --- | --- |
| p. 5, Theorem 3 | A normalized Gibbs law at temperature `t`, one rescaling about zero, an off-ball strictly positive energy condition, and an integrable rescaled envelope; it concludes convergence in law of the rescaling. | `N` only in a fixed, one-centre scaling form.  No moving two-contact parameter or matching. |
| pp. 6--7, Theorem 4 | Coercive `f`, `argmin(f)={0}`, strict polynomial degeneracy at that one minimum; it gives a fixed-well rescaled law. | Permanent local degeneracy and normalized scaling are prior methodology.  `P`, `U`, and `S` are absent. |
| pp. 7--8, Theorems 5--6 | Finitely many listed minima, coercivity, then a fixed finite-well mixture plus local conditional rescalings. | Closest multiple-minimum normalized-law theorem.  The listed minimizers do not vary or coalesce, and the conclusion is weak convergence rather than TV. |

## Exact inclusion test

For each fixed `tau>0`, the R4 rate has two global minima.  Thus Theorem 4's
single-minimum premise fails literally.  Theorem 6 permits finitely many
minima, so it is adjacent to that fixed-`tau` geometry, but it is not a
parameter-uniform theorem for a family whose minimizers collide.  At
`tau=0`, R4 has one higher-order fused minimum; treating that as a different
fixed problem does not yield a theorem uniform across `tau=0`.

| R4 feature | Bras Theorems 3--6 | Audited decision |
| --- | --- | --- |
| P: two already-degenerate minima for `tau>0` | Theorem 6 permits a finite, fixed minimizer set and local polynomial minima. | Closest fixed-configuration analogue only; no stated moving/coalescing family. |
| U: `tau=eps^(1/(m+n))*lambda` uniformly for compact `lambda` | No collision parameter or uniformity in a changing minimizer geometry was checked. | Not supplied. |
| N: normalized law | Normalized Gibbs measures and weak rescaled convergence are explicit. | Adjacent methodology only; no R4 uniform TV conclusion. |
| S: M1/T3 two-root matching | No checked separated-to-fused crossover or all-path matching theorem. | Not supplied. |
| R4 amplitude scope | Bras uses its stated smooth/local polynomial and coercivity conditions; R4 assumes only bounded continuous `rho`. | No direct instantiation. |

Therefore Bras is the closest recovered *normalized fixed-degenerate,
finite-minimum* comparator, but no theorem page supplies P+U+N+S.  This is a
non-inclusion at the checked theorem scope, not evidence that R4 is novel.

## Finite recovery boundary

The following new discovery payloads were retained on 2026-09-15.  They are
finite query results, not a claim about all literature.

| Query service | Retained payload | SHA-256 | Triage result |
| --- | --- | --- | --- |
| OpenAlex `coalescing degenerate saddle points uniform asymptotic Laplace` | `/tmp/r4_openalex_coalescing_deg_20260915.json` | `360f9122bdd0d0e417b1b10cafa9589029feb41a74f5691553ab52c733e2a2c5` | Dominated by WKB, physics, and unrelated coalescence records. |
| OpenAlex `uniform asymptotic multiple degenerate stationary points` | `/tmp/r4_openalex_multiple_deg_20260915.json` | `c374827f1c47c71f59b009c0577303818e3d29efc3dbad5703acd95603c52bd5` | No new positive real normalized-law candidate passed title/venue triage. |
| OpenAlex `coalescing stationary points arbitrary multiplicity asymptotic integral` | `/tmp/r4_openalex_arbitrary_mult_20260915.json` | `deac1fa0ef92cb304197b488bbea999f16ae2f02b7cf761caf569b3d168dfb56` | Recovered classical simple-coalescence and contour leads already bounded by the prior R4 audits. |
| OpenAlex `degenerate minima Gibbs measure parameter uniform asymptotic` | `/tmp/r4_openalex_deg_gibbs_20260915.json` | `1d78fca8d20e2d765817659d32707b104a676edb5f123516627f27154c4958f7` | Bras (2022) was the only theorem-text candidate close to `N`; its theorem pages were read above. |
| Crossref title query `coalescing saddle points arbitrary order uniform asymptotic` | `/tmp/r4_crossref_exact_20260915.json` | `41eab64114730ec00a98de5167f5198aa823b173318c3e3cd5841974b412a6ce` | Returned endpoint/simple-saddle, swallowtail/oscillatory, and review/book hits, not a P+U+N+S theorem. |

The project Euclid PDF URL was re-probed during this work but returned a
publisher HTML access page, not a PDF.  That access failure is not used for a
mathematical conclusion because the archived readable author version above
already supplies the theorem pages.

## Disposition

This recovery makes the R4 comparison matrix more precise: fixed finite
degenerate minima with normalized rescaling are established methodology;
the unclosed interface is **uniform collision of already-degenerate minima
with an R4-strength normalized law and separated/fused matching**.  The next
source action remains recovery of a theorem explicitly satisfying P+U+N+S.
R4 remains `priority_unverified`.
