# N1 affine pair-fibrewise parent containment evidence (2026-09-24)

Status: **focused serial replay passed.**

## Artifact

`N1AffinePairFibrewiseParentContainment20260924.lean` supplies:

- the exact pair-reindexed existing parent-square family;
- measurable tangent traces of the same `affineJointImage ... p`;
- measurable parent tangent interval/cross-trace intersections;
- ordered-base containment in the same pair's base;
- the zero global normal coordinate of every refined centre;
- all-pair physical-cell containment under a common-radius lower bound;
- equivalence of pair-uniform and natural-index-uniform positive radii; and
- packaged existence of the measurable common window, measurable base family,
  and literal containments.

## Focused replay

The integration owner ran:

```sh
lake env lean \
  Research/NoiseSelectedRectification/N1AffinePairFibrewiseParentContainment20260924.lean
```

The command passed. Printed declarations depend only on `propext`,
`Classical.choice`, and `Quot.sound`.

## Current claim boundary

This is kernel-checked containment middleware. It neither proves a
positive uniform radius nor constructs the all-pair live Gaussian local
bounds.  No N1/G2/posterior gate is promoted.
