# N1/G2 affine relative-interior boundary middleware

## Construction audit

The actual canonical child is not an open or relatively open member of the
original source cover.  It is

```text
(source k \ ⋃ j < k, source j) ∩ zeroFibre.
```

Every `source j` is open, but subtracting the earlier open sources can remove
interior at their boundary.  The already formalized interval example in
`G2_2DisjointificationInteriorObstruction20260923` proves this is a real
logical obstruction: `1` belongs to the second child of the open cover
`(-1,1), (0,2)`, while no ball around `1` lies in that child.

## Static middleware

`N1AffineCanonicalRelativeInteriorBoundaryMiddleware20260924.lean` splits
each literal affine child exactly into:

1. `affineCanonicalRelativeInteriorCore`, the current source minus the
   closure of all earlier sources, intersected with the zero fibre;
2. `affineCanonicalBoundaryRemainder`, the points outside the earlier sources
   but in their closure.

The core is relatively open in the zero fibre and is contained in the same
literal child.  Hence every point of an old-row/core cross-image constructs an
`AffinePairRelativeInteriorCentre` at the same pair `(i,k)`.  The literal
cross-image has an exact core-plus-boundary decomposition, so no point loss is
hidden.

## A.e. route and remaining fact

`ae_mem_iUnion_relativeInteriorCore_of_boundary_null` proves the useful
measure-theoretic handoff: if every displayed boundary remainder is null for
the caller's measure, the safe cores cover the zero fibre almost everywhere.

The nullity premise is not available from the existing source API.  The API
only says the sources are open.  Even on a real line, an open set can have a
positive-measure frontier (take the complement of a fat Cantor set), so
ambient openness plus affine dimension does not prove `H¹`-null boundaries.
An actual producer needs extra source regularity (interval/ball/polyhedral
sections, or a direct `H¹` boundary-null certificate).

The current `PairSpecificAffineC1CandidateAtlas` and
`CountableRefinedCellCoverCertificate` require setwise equality, not an a.e.
cover.  Therefore the a.e. theorem cannot be inserted into that assembly
without a parallel measure-aware owned-cover interface, or without retaining
the boundary as separate cells with a different local theorem.

The explicit global affine chart does not by itself bypass the issue:
`G2_2AffineGlobalChartCanonicalBridgeObstruction20260924` already proves that
global invertibility does not imply containment in the independently selected
canonical source required by the existing same-cross-image consumer.

Focused and registered full replays passed.  The declarations use only
`propext`, `Classical.choice`, and `Quot.sound`; no boundary-null conclusion is
asserted without the explicit measure-specific premise.

Subsequent registered work discharges that premise for ambient `H¹` in the
literal affine model by unfolding the canonical sources to Euclidean balls.
This middleware remains generic and correctly retains the premise for other
measures and geometries.
