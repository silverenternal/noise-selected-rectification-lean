# G2-2 affine-sheet canonical COV cell evidence (2026-09-23)

## Scope

`G2_2AffineSheetCanonicalCOVCell20260923.lean` specializes the existing
pointwise canonical owned-cell theorem to the literal Euclidean affine-sheet
skeleton.  For every `x : affineSheetPlaneStratum ()`, it now proves:

1. existence of `r,c` satisfying the complete
   `IsCanonicalOwnedCOVCell affineSheetNSRSSkeleton ... () x r c` contract;
2. a concrete Borel physical subcell, chosen as
   `localCOVCellSource (x : Plane) r`, with literal containment in that source
   and with `x` in the cell;
3. the exact residual ownership equation on that cell:
   `forward z = target ↔ z ∈ affineSheetPlaneStratum ()`.

The source cell is a metric ball and is therefore an actual measurable
physical set, rather than a product-coordinate proxy.

## Verification

```text
lake env lean Research/NoiseSelectedRectification/G2_2AffineSheetCanonicalCOVCell20260923.lean
```

completed successfully on 2026-09-23.  The three `#print axioms` reports list
only Lean's standard `propext`, `Classical.choice`, and `Quot.sound`; the file
contains no `sorry` or `sorryAx`.

## Boundary

This closes the former pointwise affine-sheet cell/source-certificate gap.
It does **not** provide `HasCanonicalNearLevelNonescape`, a Borel global
allocation, an explicit product-coordinate window/cylinder, frozen-density
integrability, slice charge, a tail estimate, or a Bernstein--von Mises
conclusion.  Those are distinct hypotheses of
`G2_2ConcreteFiniteLinearComposition20260923` and cannot be inferred from a
local COV certificate alone.
