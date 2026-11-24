# R4 coalescing Voronoi Gaussian branch atom (2026-09-19)

Status: **kernel-checked scalar branch formula; conditional predecessor only.**

`R4CoalescingVoronoiGaussianBranchAtom20260919.lean` turns the midpoint
Voronoi identity into an exact branchwise formula.  For `0 < l`,

```text
y ≤ l/2  -> nearestGaussianEnvelope σ l y = gaussianProfile σ y,
l/2 < y  -> nearestGaussianEnvelope σ l y = gaussianProfile σ (y-l),
```

and the corresponding weighted expressions are exactly `ρ 0` and
`ρ (δ*l)` times those profiles.  The midpoint partition is exhaustive by
`le_or_gt`.  The result is suitable as the pointwise input to a measurable
half-space integral split, but this file does not assert measurability,
evaluate a truncated Gaussian integral, prove normalization, or make an
asymptotic/NSR-S claim.

## Verification

From repository root:

```bash
lake env lean Research/NoiseSelectedRectification/R4CoalescingVoronoiGaussianBranchAtom20260919.lean
```

The module is listed in `lakefile.lean` and imported by
`scripts/NSRTrustedBoundary.lean`.  Its public declarations use only
`propext`, `Classical.choice`, and `Quot.sound`.

R4 remains `priority_unverified`; the geometry still needs a genuine
measurable Gaussian branch integration bridge before it can support a law or
publication-level conclusion.
