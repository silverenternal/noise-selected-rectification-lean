# G1-2 local-COV containment obstruction

Date: 2026-09-19

Status: **passed as a scoped obstruction; G1-2/G2-1 remain in progress.**

`P2AllocatedRectangleLocalCOVContainmentObstruction.lean` gives a finite
kernel-checked model with `chartTarget = (-2,2)`, `ownedSource = (-1,1)`,
`rectangle = (0,2)`, and identity inverse.  The rectangle lies in the chart
target and the inverse agrees exactly with the chart inverse, but the rectangle
does not lie in the owned source (witness `3/2`).  Therefore the current
actual-rectangle conclusions (`C ⊆ chart.target` and inverse/chart agreement)
cannot discharge the `rectangle ⊆ localCOVCellSource` premise used by the
canonical base-footprint interface.

Verification:

```sh
lake env lean Research/NoiseSelectedRectification/P2AllocatedRectangleLocalCOVContainmentObstruction.lean
```

The four declarations use only `propext`, `Classical.choice`, and `Quot.sound`.
This does not assert an NSR-S counterexample; it isolates the missing logical
implication in the current interfaces.

Final integrated replay: FlowA 9497 jobs; trusted boundary 12631 declarations;
coverage 363 cited / 847 closure; missing and uncovered both zero. The earlier
transient dependency-build report is resolved; the obstruction itself remains
an abstract scope diagnostic, not an NSR-S counterexample.
