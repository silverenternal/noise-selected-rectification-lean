# G2-2 affine first-cell retained packaging blueprint (2026-09-24)

## Exact producer

Replay the real parameterized area constructor, keeping its literal choices

```text
selectedWindow(z) = commonWindow(z) ∩ ball(z, ε(z))
U(i)              = refinedSourceWindowNeighborhood(..., selectedWindow, center(i))
B(i)              = disjointifyCover U i.
```

The existing result exports `B`, but forgets `U`.  The strengthened result
must derive, rather than assume,

```text
IsOpen (B 0),          center(0) ∈ B 0.
```

The proof atom is `disjointifyCover U 0 = U 0`, followed by the already
proved openness and centre-membership of the refined source window.  All
existing measurability, disjointness, coverage, actual-slice image,
continuity, floor-window containment, and Hausdorff reassembly conclusions
must be preserved literally.

## Concrete affine package

Instantiate that strengthened producer with the actual affine intrinsic
density floor family.  Package the returned objects into the same
`ContinuousFloorRefinedAnchoredSliceAllocation`; retain alongside it:

1. the derived label-0 open/centred ambient cell;
2. a positive closed ball in the selected Euclidean coordinate at the same
   literal centre `A.allocation.anchored.center 0`, contained in the real
   chart target and carrying literal equality between `actualZeroSlice` and
   the chart inverse;
3. a positive certified area radius at that same centre, with the exact
   all-measurable-subcell `volume = H^1(image)` formula.

The inverse ball is obtained from
`exists_owned_common_euclidean_topological_zeroSlice_window`; the area radius
is obtained from `exists_affineAnchoredCertifiedAreaWindow`.  Neither datum is
a free premise.

## Failure gate

Do not claim the whole returned tangent cell lies in the independently
chosen inverse ball.  The current local-section producer does not expose the
radius needed to prove that containment.  Also do not extend the open/centred
fact to every label: repeated parent windows make later disjointified cells
empty.  The package closes the label-0 producer only.

## Promotion evidence

Promotion requires a fresh `lake env lean` check of the independent module
and `#print axioms` output containing only the repository's accepted standard
axioms.  This scoped result does not close general G2 or same-child canonical
incidence.
