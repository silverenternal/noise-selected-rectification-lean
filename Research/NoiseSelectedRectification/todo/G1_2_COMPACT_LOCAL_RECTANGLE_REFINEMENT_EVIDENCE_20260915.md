# G1-2 compact local rectangle refinement

Date: 2026-09-15

Status: **passed local and finite restricted atoms; general G1-2 remains open.**

`P2NSRSCompactCoreLocalProductRectangles.lean` simultaneously derives for a
compact core of one literal stratum a finite cover by genuine F-derived
normal-times-tangent inverse rectangles, a finite canonical-source cover with
one positive COV radius and determinant lower bound, and the actual ambient
square-COV identity for each selected source.

`P2NSRSAllocatedRectangleIntersection.lean` proves that intersecting a
finite Borel rectangle family with the promoted allocation has a measurable,
pairwise-disjoint exact finite reassembly on the restricted physical region.
The literal target-fibre bases reassemble exactly as well. When a rectangle
is certified inside one source, its resulting base and frozen footprint are
Borel.

`P2NSRSSourceLocalNormalSectionEstimate.lean` proves the exact product
Tonelli estimate on `normalWindow x baseFootprint` for one certified source.
It retains its pointwise product-envelope premise; this premise is not
derived for a globally allocated subcell.

The result does not show that allocation intersections fill the source-local
normal rectangle, that their nonzero normal sections use the frozen base
footprint, or that local charges sum without a new overlap/remainder proof.
Those are the remaining G1-2/G2-2 obligations.

Verification:

```sh
lake build Research.NoiseSelectedRectification.P2NSRSCompactCoreLocalProductRectangles \
  Research.NoiseSelectedRectification.P2NSRSAllocatedRectangleIntersection \
  Research.NoiseSelectedRectification.P2NSRSSourceLocalNormalSectionEstimate
lake env lean scripts/NSRTrustedBoundary.lean
```
