# N1 affine all-index positive-square obstruction semantic audit (2026-09-24)

## Literal-object check

The rejected family is exactly the physical cell shape used by the current
local affine normal-tube chain:
`affineSquareAmbientPullback (affineSheetGlobalProductCoordinate centre) δ`.
The centre is exactly the `center n` field of
`affineChildBoundaryRefinedAllocation A hnonescape hne`, and the two indices
are the actual encodings `Nat.pair i 0` and `Nat.pair i 1`.

Unfolding the refined allocation shows that both centres are the same old
anchored centre `A.allocation.anchored.center i`.  No equality between
independently constructed allocations, charts, cells, measures, or selected
sources is used.

## What the theorem rules out

For every radius function positive at every encoded index, the full literal
square family is not pairwise disjoint.  The shared centre is an explicit
point in both cells.  Thus the existing `(0,0)` square cannot be copied to all
encoded `(i,k)` indices and then passed unchanged to the one-time ambient
reassembly theorem.

This obstruction occurs before any question about uniform constants.  Even a
single common positive radius and a single common finite normal constant
would leave the centre overlap unchanged.

## Uniform-constant boundary

The current finite constant is constructed only after choosing one
`AffineC1AlignedFirstNormalTubeCell` at anchored/canonical index `(0,0)`.
Its determinant bound `H` comes from compactness of that selected cell, while
`alignedEnvelopeBaseScale`, `alignedNormalIntegralConstant`, the selected
inverse radius, and the selected local inverse are fields or functions of the
same witness.  No existing theorem identifies these values under translation
or bounds their supremum over all refined indices.  Constant affine
derivatives alone therefore do not furnish the missing uniform statement for
the selected strict-IFT objects.

## Safe middleware

Two distinct restrictions are now explicit:

1. `affineChildBoundaryDisjointifiedPositiveSquare` gives Borel, pairwise
   disjoint positive-dimensional ambient candidates by the existing ordered
   `disjointifyCover`; each result is a subset of its exact raw square.  A
   future local certificate must be restricted monotonically to that exact
   subset and must still prove same-index base-footprint incidence.
2. `affineChildBoundaryClippedSquare` intersects a raw square with its literal
   same-index `affineChildBoundaryImage`.  It is Borel and globally pairwise
   disjoint, but lies in the zero fibre.  It is valid trace/source accounting,
   not a positive-thickness physical tube.

Neither construction silently turns a zero-fibre cross-image into a physical
normal tube.  The next producer must combine ambient disjointification with a
same-index local COV/area certificate on the restricted physical cell.
