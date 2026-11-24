# G2-2 selected-square ambient-source blueprint (2026-09-24)

## Exact local goal

For every fixed `q : affineSheetPlaneStratum ()`, produce a positive `δ` such that the literal ambient pullback of the global product-coordinate square at `q` lies in the actual source selected by `rankSelectedOrthogonalProductChart`; pair this containment with the already established frozen-product/raw-ambient mass equality on the same square.

## Predecessors

1. `exists_affineSelected_coordinateSquare_rawFrozen` gives `δ > 0` and pointwise selected-source membership of the explicit inverse on the square.
2. `affineSheetGlobalProductCoordinate_left_inv` turns that inverse membership into ambient-pullback membership.
3. `lintegral_frozenSeed_affineCoordinateSquare_eq_ambientRaw` supplies the exact raw/frozen mass equality.

## Atomic proof

Given `z` in the ambient pullback, apply predecessor 1 to `affineSheetGlobalProductCoordinate z`; predecessor 2 rewrites its inverse to `z`. Retain predecessor 3 unchanged.

## Failure gate

The produced source is the strict-IFT chart source. It is not a `localCOVCellSource`, canonical owned COV cell, or derivative-kernel normal/tangent product cell. If a downstream consumer demands any of those objects, this theorem is insufficient unless an explicit map/containment/measure/charge bridge is supplied.
