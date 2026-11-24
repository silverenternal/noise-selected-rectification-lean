# Independent audit: R4 Bras fixed-degenerate Gibbs comparator

Status: **source identity and scoped non-inclusion verified.**  This audit
checks `R4_BRAS_2022_FIXED_DEGENERATE_GIBBS_COMPARATOR_20260915.md` against
the independently retained primary-text extraction rather than using search
metadata as theorem evidence.  It establishes no priority or novelty claim.

## Audit material

The primary identity is Pierre Bras, *Convergence rates of Gibbs measures
with degenerate minimum*, **Bernoulli** 28(4) (2022), DOI
[`10.3150/21-BEJ1424`](https://doi.org/10.3150/21-BEJ1424), author version
arXiv `2101.11557v2`.  The independent R7 recovery retained a 25-page PDF
with SHA-256

```text
7f2e77420e86dd43feeaf0c7b7ba5d145aeb6698f1d758a655ca8f6deb5be179.
```

Its independently checked locators are arXiv p. 5 (Theorem 3), pp. 6--7
(Theorem 4), and pp. 7--8 (Theorems 5--6), as recorded in
`R7_BRAS_2022_DEGENERATE_GIBBS_INDEPENDENT_AUDIT_20260915.md`.  The present
audit deliberately relies on those theorem pages, not on the blocked
Project-Euclid PDF probe.

## Claim check

| R4 comparator-record claim | Theorem-page evidence | Audit decision |
| --- | --- | --- |
| Bras treats normalized small-temperature Gibbs laws and rescaled limits. | Theorems 3--6 define the Gibbs law and conclude convergence in law after their displayed local rescalings. | Accurate. |
| Theorem 4 is one-minimum/coercive. | Its checked hypotheses include `argmin(f)={0}` and coercivity. | R4 at fixed positive `tau` has two zero-energy minima, so direct use of Theorem 4 is excluded. |
| Theorem 6 is the closest finite-multiple-minimum result. | The checked statement uses finitely many listed minima and local conditional rescalings. | Accurate as a qualified comparison, not as a direct R4 application. |
| Bras lacks a theorem uniform through a collision of those minima. | The checked theorem statements index temperature and fixed wells; no varying collision parameter, compact parameter region, or coalescing-minimizer conclusion occurs in them. | Accurate at the checked statement scope. |
| Bras does not prove R4 compact-parameter TV or M1/T3 matching. | The stated outcomes are weak local-law limits.  No TV conclusion or separated/fused R4 matching formula appears in the checked Theorems 3--6. | Accurate at the checked statement scope. |

The audit also checks the logical direction: the absence of a P+U+N+S
statement from the read pages is only a **scoped non-inclusion**.  It cannot
support a claim that no such source exists or that R4 is first/new.

## Reproducibility and disposition

The R4 recovery records the exact five 2026-09-15 query payload hashes and
the source locator.  `git diff --check` is the only relevant repository
format validation because no manuscript statement or theorem was changed.
The record is coherent with the existing Temme/Bleistein/Bennett/
Berglund--Gentz and normalized-law source boundaries.  R4 remains
`priority_unverified`.
