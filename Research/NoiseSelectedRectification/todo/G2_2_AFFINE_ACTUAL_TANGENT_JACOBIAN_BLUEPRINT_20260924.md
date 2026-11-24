# G2-2 affine actual-tangent Jacobian blueprint (2026-09-24)

## Exact goal

For `x : affineSheetPlaneStratum ()`, let

```text
p0 := euclideanRankSelectedProductCoordinate affineSheetPlaneForward ... x x.
```

Prove on one positive closed ball around `p0.snd` that

```text
normalGramFactor
  (actualTangentMap affineSheetNSRSSkeleton ... x (p0.fst,t)) = 1.
```

The map is the derivative of the selected strict Euclidean local inverse
composed with the literal `WithLp 2` tangent inclusion.  It is not the
residual normal restriction.

## Atomic proof chain

1. The affine forward map has the same Fréchet derivative at every point.
   Therefore the frozen projected residual `derivativeRangeResidual ... x`
   also has the same derivative at every point.
2. Hence the derivative of the exact Euclidean product coordinate sends a
   member of the frozen derivative kernel to the pure tangent block
   `euclideanProductInr ... k` at every physical point.
3. On the owned differential ball, the derivative of the selected local
   inverse is a left inverse of that exact coordinate derivative.
4. Applying the left-inverse identity to the ambient coercion of `k` proves
   the literal linear-map identity

   ```text
   actualTangentMap ... x p = kernel.subtypeL.
   ```

5. `kernel.subtypeₗᵢ.normDet_eq_one` gives the required Gram identity.
6. Restrict the owned `WithLp 2` ball to its tangent block, then intersect its
   radius with the existing actual-zero-slice area radius.  This removes the
   former unit-Jacobian premise from the local affine area producer.

## Predecessors

* `exists_owned_euclideanLocalInverseDifferentialBall`
* `fderiv_euclideanRankSelectedProductCoordinate`
* `orthogonalSubmersionChartDerivative_apply_tangent`
* `exists_local_affineActualZeroSlice_volume_eq_H1_of_unitJacobian`

## Failure gate

The proof must fail if the derivative of the projected residual is not
constant: then the frozen tangent vector need not be killed by the live
residual derivative.  No theorem about
`rankSelectedNormalRestriction affineSheetPlaneForward x` may replace the
actual inverse tangent map.  Ball, centre, map, kernel subtype, and `WithLp 2`
coordinate must remain literal throughout.

