# G2-2 affine anchored base-footprint alignment semantic audit (2026-09-24)

## Existing-data audit

`ContinuousFloorRefinedAnchoredSliceAllocation` retains:

- the literal centre, ambient cell, and tangent cell;
- exact equality between `actualZeroSlice '' tangentCell i` and
  `ambientCell i ∩ zeroFibre`;
- continuity on `tangentCell i`.

It does not retain:

- any relation between an independently supplied
  `canonicalOwnedBaseFootprint ... cell` and `ambientCell i`;
- injectivity of `actualZeroSlice` on the union of that footprint with the
  anchored tangent cell.

Continuity cannot replace either missing datum.  Equality of the tangent-cell
image with the physical base also cannot pull back an arbitrary footprint
image without injectivity.

## Literal object check

The middleware uses one actual-zero-slice map with the exact anchored centre
`A.allocation.anchored.center i` throughout.  Its physical base uses the same
allocation and ambient index `i`.  No canonical index, alternate chart,
global affine coordinate, or raw rectangle is substituted.

## Claim boundary

The result proves only source-set containment under the explicit alignment
structure.  It constructs no alignment instance for the selected square and
asserts no canonical-child, area, measure-preserving, density, charge, tail,
or posterior conclusion.
