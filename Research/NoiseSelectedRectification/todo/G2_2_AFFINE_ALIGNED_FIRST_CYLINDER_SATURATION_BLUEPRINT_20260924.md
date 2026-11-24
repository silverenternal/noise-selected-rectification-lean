# G2.2 affine aligned first-cell cylinder saturation blueprint (2026-09-24)

## Exact target

For a literal
`P : AffineAlignedFirstNormalTubeCell q hnonescape`, construct a set
`normalWindow` in the derivative-range normal subtype at the stored anchored
centre and prove

```lean
IsCylindricalNormalDomain affineSheetNSRSSkeleton
  affineSheetNSRSSkeleton_hasCleanStratumCompatibility
  (affineAnchoredStratumCenter P.R.A 0 : Plane) P.cell normalWindow.
```

The physical cell, centre, selected rank chart, and canonical coordinate
subcell must be exactly the objects stored by `P` and consumed by
`AffineAlignedFirstNormalTubeCell.lintegral_cell_le_normalConstant_mul_sliceCharge`.

## Predecessors

- `G2_2AffineAlignedFirstNormalTubeCell20260924`: the same selected square and
  anchored centre, including selected-source containment.
- `G2_2CanonicalEuclideanCoordinateIdentification20260921`: the canonical
  coordinate subcell is the literal rank-selected chart image.
- `G2_2AffineSheetRankChartCoordinateEquivariance20260923`: both displayed
  coordinate components have the affine formula needed for separation.
- `P2NSRSCylindricalNormalDomain`: exact consumer interface.

## Atomic proof skeleton

1. Rewrite the canonical coordinate subcell as the image of the literal
   rank-selected chart on `P.cell`.
2. Compute the affine chart's normal component from the vertical coordinate
   and its tangent component from the horizontal displacement from the stored
   centre.
3. Define independent open intervals in these two one-dimensional subtype
   coordinates using `P.squareRadius` and the global-coordinate centre.
4. Prove both directions of the exact product-membership statement.  In the
   reverse direction, assemble the unique ambient point with the prescribed
   vertical and horizontal coordinates and prove it lies in the same square.
5. Verify that the stored centre's base normal coordinate belongs to the
   normal interval, using the positive square radius retained by `P.window`.

## Failure / retirement gate

If the current library lacks enough subtype-coordinate formulas to carry out
step 2 without replacing the selected chart, first prove a reusable typed
middleware theorem whose sole additional premise is an exact rank-chart image
factorisation.  Record the missing affine factorisation as an explicit open
producer; do not claim cylinder saturation from measurability, source
containment, or the global chart alone.

## Non-claims

This atom supplies only cylinder saturation.  It does not prove the
live/frozen density envelope, its normal integral bound, physical COV
integrability, generic G2, or a posterior tail theorem.

## Implemented status

The module `G2_2AffineAlignedFirstCylinderSaturation20260924` completes the
direct affine factorisation and also retains an exact typed boundary:

- the stored anchored centre lies in the same physical square;
- its base normal coordinate lies in the normal projection of the same
  canonical coordinate subcell;
- equality of global first coordinates implies equality of selected normal
  coordinates;
- equality of global second coordinates implies equality of selected tangent
  coordinates, because their difference lies in the literal affine normal
  space and is killed by the horizontal-kernel projection;
- mixing the global first coordinate of one square point with the global
  second coordinate of another stays in the same square and realizes the
  requested selected normal/tangent cross-pair;
- rectangular mixing of the two literal projections constructs the requested
  `IsCylindricalNormalDomain`;
- conversely, such a certificate with that literal normal projection implies
  rectangular mixing.

Thus `hasAlignedCoordinateRectangularMixing` proves the formerly open
set-theoretic producer, and `cylindricalNormalDomain` closes the literal
cylinder interface for every aligned first cell.
