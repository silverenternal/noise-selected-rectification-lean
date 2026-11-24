# N1 affine pointwise-weighted intrinsic reassembly semantic audit (2026-09-24)

## Status

`passed_scoped`; registered.  Focused and full-tree replay passed; the
trusted boundary uses only `propext`, `Classical.choice`, and `Quot.sound`.

## Same-object table

| role | literal object |
|---|---|
| pair index | `p : ℕ × ℕ` everywhere |
| anchored centre | `A.allocation.anchored.center p.1` |
| source cell | `affineJointCell A (affineCanonicalChild hnonescape hne) p.1 p.2` |
| source map | `actualZeroSlice ... (A...center p.1)` |
| concrete base | `affineJointImageTangentBase A hnonescape hne p` |
| ambient image | `affineJointImage A hnonescape hne p` |
| base measure | real Lebesgue `volume` |
| image measure | ambient `euclideanHausdorffMeasure 1` |
| density | literal `ofReal (closedGridDerivedIntrinsicGqIntegrand q ... z)` |

No index, centre, map, image, measure, or density changes during the local
proof.

## Actual-zero-slice lift

For a point in the concrete base, membership in the same cross-image is
definitionally an existence statement for a tangent point in the same joint
cell.  `affineConcreteActualZeroSliceLift` uses `Classical.choose` only to name
that witness.  Its membership and image equality are separately proved.

The lift is total by returning zero outside the base; every theorem about its
joint-cell membership or actual-zero-slice value explicitly assumes base
membership.

## Measure transport

The weighted transport uses the already established isometry
`affineSheetHorizontalParam` and its exact measure pushforward.  It does not
infer a global Jacobian identity for the independently selected local inverse.
The literal actual-zero-slice map enters through the proved pointwise equality
with the horizontal map on the chosen lift.

## Intrinsic measure and reassembly

The affine skeleton has exactly one stratum of dimension one.  On each Borel
cross-image, its `G_q`-weighted `H¹` integral equals the project
`intrinsicMeasure`.  The globally pairwise-disjoint cross-images reassemble
the zero fibre, so countable additivity charges each image exactly once.
