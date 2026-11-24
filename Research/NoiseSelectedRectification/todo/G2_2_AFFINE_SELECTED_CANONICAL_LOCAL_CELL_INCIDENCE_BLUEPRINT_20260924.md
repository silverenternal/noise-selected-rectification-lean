# G2-2 affine selected-square/canonical-local-cell incidence blueprint (2026-09-24)

## Exact local goal

For a fixed `q : affineSheetPlaneStratum ()` and positive cap `R`, construct
one radius `r ≤ R`, one `IsCanonicalOwnedCOVCell` at `q`, and one positive
explicit global-coordinate square such that the literal global inverse of
every point of that square belongs both to `localCOVCellSource q r` and to the
actual strict-IFT selected source at `q`.

## Predecessors

1. `exists_affineSheet_selectedSource_fixedLocalCOVCell` supplies the same
   local-COV ball and actual selected source, with a common positive radius.
2. `exists_affineCoordinateSquare_subset_globalCoordinateBall` supplies a
   positive coordinate square inside the global-coordinate image of that ball.
3. `affineGlobalCoordinateBall_eq_preimage` rewrites membership in this image
   into literal inverse membership in the ambient ball.

## Atomic proof

Use predecessor 1 at the requested cap. Apply predecessor 2 to its positive
radius. Rewrite each square membership with predecessor 3. The resulting ball
membership is definitionally membership in `localCOVCellSource`; apply the
selected-source containment supplied by predecessor 1 separately.

## Failure gate

The conclusion only has ambient source membership. It has no
`canonicalOwnedCoordinateSubcell`, derivative-kernel/tangent coordinate map,
product-measure/RN equality, live-density identity, allocated child, or
`sliceCharge` term. Any proposed use as a canonical tail/coarea/posterior
bridge fails the type check unless those further objects are produced for this
same square and same cell.
