# R4 coalescing Voronoi half-space atom (2026-09-19)

Status: **kernel-checked scalar geometry atom; conditional predecessor only.**

`R4CoalescingVoronoiHalfspaceAtom20260919.lean` proves that, for a positive
contact separation `l`, the nearest-contact partition has the exact midpoint
description

```text
|y| ≤ |y-l|  ↔  y ≤ l/2,
|y-l| < |y| ↔  l/2 < y.
```

It also transports these identities through the existing selector:
`nearestContact l y = 0 ↔ y ≤ l/2` and
`nearestContact l y = l ↔ l/2 < y`.  The proof reduces absolute-value
comparison to squared comparison and uses only `0 < l` for the strict midpoint
separation.  The tie belongs to the zero branch exactly as in the selector
definition.

This is an exact pointwise partition useful for branchwise integration.  It
does not prove a Gaussian integral, a moving-parameter asymptotic, a TV bound,
an NSR-S selection theorem, novelty, or publication readiness.  R4 remains
`priority_unverified`.

## Reproducibility and trust boundary

From the repository root:

```bash
lake env lean Research/NoiseSelectedRectification/R4CoalescingVoronoiHalfspaceAtom20260919.lean
```

The module is registered in `lakefile.lean` and imported by
`scripts/NSRTrustedBoundary.lean`.  Its four public theorems report only
`propext`, `Classical.choice`, and `Quot.sound` in `#print axioms`.
