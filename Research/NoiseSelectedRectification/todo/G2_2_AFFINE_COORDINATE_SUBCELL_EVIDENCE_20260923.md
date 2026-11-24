# G2-2 affine coordinate-subcell evidence — 2026-09-23

## Implemented atomic result

`G2_2AffineSheetCoordinateSubcell20260923.lean` specializes
`exists_compact_owned_euclideanLocalInverseCOVCell` to the literal Euclidean
residual `(s,v) ↦ v` and its exact affine zero sheet.

For every actual affine-sheet base point it proves existence of a positive
radius compact coordinate ball `C` with:

- Borel/compact coordinate domain and Lipschitz local inverse;
- containment in the actual Euclidean rank-selected chart target;
- equality of the constructed inverse with the actual chart inverse on `C`;
- pointwise `C¹` regularity;
- exact recognition of the affine sheet as the frozen zero-normal coordinate;
- the ambient square change-of-variables identity for every real integrand.

## Verification

```text
lake env lean Research/NoiseSelectedRectification/G2_2AffineSheetCoordinateSubcell20260923.lean
```

passed. The printed declaration uses only `propext`, `Classical.choice`, and
`Quot.sound`; no `sorryAx` appears.

## Boundary

This does **not** produce a positive normal cylinder for the coordinate cell:
the existing compact ball is a metric ball in product coordinates, and a ball
is generally not a Cartesian product of a normal window with a tangent set.
It also does not identify its inverse image as a canonical allocated physical
cell, establish the live Gaussian density envelope, or provide a slice-charge
bound. These remain explicit hypotheses of
`G2_2ConcreteFiniteLinearComposition20260923`.
