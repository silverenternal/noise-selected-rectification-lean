# Actual affine selected cells in one global product coordinate (2026-09-26)

## Atomic statement

`N2AffineSelectedGlobalCoordinateAllocation20260926.lean` transports every
**actual** near-level canonical allocated physical cell of the literal affine
NSR-S witness through the same globally invertible coordinate
`affineSheetGlobalProductCoordinate`. The resulting family is Borel and
pairwise disjoint. The proof uses the existing allocated-cell measurability
and disjointness, the global inverse's continuity, and global injectivity.

This creates the proper input for a single global product/Fubini estimate of
finite-noise mass. It does not assert that each cell's *local strict-IFT chart
image* is globally disjoint, or that a cell's tangent projection is contained
in its selected zero section.

## Check

```sh
lake env lean Research/NoiseSelectedRectification/N2AffineSelectedGlobalCoordinateAllocation20260926.lean
```

Exit code 0. The two exported declarations are
`measurableSet_affineSelectedGlobalCell` and
`pairwiseDisjoint_affineSelectedGlobalCell`; `#print axioms` reports only
`propext`, `Classical.choice`, and `Quot.sound` for each.

## Remaining dependency

To turn this into a uniform normalized finite-noise tail, the existing
`GaussianPriorCompatibility` density and
`measurePreserving_affineSheetGlobalProductCoordinateInv` must be composed
for the **actual allocated-cell likelihood**, followed by an
epsilon-independent integrable tangent tail bound. Disjointness and
measurability alone give a correct sum-to-union interface, not a per-cell
zero-section Gq charge or a posterior limit.
