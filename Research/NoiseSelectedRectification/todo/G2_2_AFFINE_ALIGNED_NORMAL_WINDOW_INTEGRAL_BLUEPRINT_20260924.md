# Affine aligned projected normal-window integral — blueprint (2026-09-24)

## Exact atom

Fix an `AffineAlignedFirstNormalTubeCell P`.  The cylinder middleware has
already fixed the only admissible normal window:

```text
alignedNormalWindow P =
  {a | ∃ t, (a,t) ∈ alignedCoordinateSubcell P}.
```

This is an existential projection of the literal canonical coordinate
subcell, not a caller-chosen ball.  Prove:

1. this exact projection window is open and hence measurable;
2. it is contained in the normal projection of the certified selected-chart
   closed area ball stored in `P.window`;
3. the intrinsic centred envelope

   ```text
   ofReal (exp (-‖a - affineAlignedNormalCenter P‖² / 2))
   ```

   is measurable and at most one;
4. its integral over the exact projection window is bounded by the volume of
   that finite closed normal ball;
5. every constant rescaling inherits the corresponding rescaled finite
   bound.

## Dependency and proof skeleton

The predecessor is
`G2_2AffineAlignedFirstCylinderSaturation20260924`.  The proof keeps all
objects literal:

1. `P.cell` is open because it is the continuous preimage of a product of
   open intervals;
2. `P.cell` lies in the selected partial-homeomorphism source, so its actual
   Euclidean selected-chart image is open;
3. the existing exact `WithLp.toLp` identification transports openness back
   to `alignedCoordinateSubcell P`;
4. the first projection is an open map, giving openness of the exact
   `alignedNormalWindow P`;
5. the stored `chartImage_subset_areaBall` certificate and
   `WithLp.dist_fst_le` put every point of this window in the certified normal
   closed ball;
6. monotonicity reduces the intrinsic-envelope integral to that ball's Haar
   volume, which is strictly below `∞` in the finite-dimensional normal
   subtype.

## Handoff and failure gate

The downstream coupled-envelope middleware proves separately that its scalar
Gaussian factor equals this intrinsic envelope at the zero-fibre centre and
then applies the constant-rescaling theorem.  This file does not identify the
live inverse-COV density with the synthetic coupled density.

No equality between `alignedNormalWindow P` and a metric ball is asserted.
The certified closed ball is only a proved containing set.  Cylinder
saturation still requires the exact rectangular-mixing producer recorded in
the cylinder module, and live-density domination remains a separate analytic
premise.

