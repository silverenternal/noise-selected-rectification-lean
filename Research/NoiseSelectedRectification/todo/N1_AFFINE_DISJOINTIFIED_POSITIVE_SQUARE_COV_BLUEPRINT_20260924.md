# N1 affine disjointified positive-square COV blueprint (2026-09-24)

## Target

Determine exactly which local facts survive replacement of the literal raw
positive square by `affineChildBoundaryDisjointifiedPositiveSquare`, while
keeping the same refined allocation, centre, index, coordinate map, measures,
and densities.

## Atomic proof route

1. For any Borel physical cell `S`, define its literal coordinate trace as
   `affineSheetGlobalProductCoordinateInv ⁻¹' S`.
2. Use the existing measure-preserving global inverse and pointwise
   raw/frozen-density identity to prove exact COV on `S`.
3. Specialize to the ordered-disjoint square.  Use its literal subset of the
   parent square to inherit a raw integral bound and finiteness.
4. Prove base-footprint monotonicity into the same `affineJointCell`; restrict
   an existing same-index area certificate using the already proved `mono`
   constructor.
5. Test cylinder retention with constant radius at encoded indices
   `Nat.pair 0 0` and `Nat.pair 0 1`.

## Falsification branch

Both encoded indices use old anchored centre zero.  Their constant-radius raw
squares are identical, and `Nat.pair 0 0 < Nat.pair 0 1`; hence ordered
subtraction makes the latter cell empty.  This is the exact obstruction to
claiming a nontrivial normal tube at every child index.

## Replacement design

At a fixed coordinate chart, disjointify only the tangent base family and
then form `normalWindow ×ˢ disjointifyCover base n`.  Prove Borelness,
pairwise disjointness, and exact union reassembly.  Pulling this design back to
physical space remains a separate chart-alignment task.

