# G2-2 affine actual-tangent unit-area blueprint (2026-09-24)

## Goal

Instantiate the retained area certificate from the literal local area theorem.
The required atomic chain is:

1. prove the derivative-tangent kernel has dimension one;
2. rewrite its `euclideanHausdorffMeasure 1` as `volume`;
3. on a Borel subcell of the exact certified ball, use unit
   `normalGramFactor (actualTangentMap ...)` to reduce the area integrand to
   one;
4. obtain `volume cell = H¹ (actualZeroSlice '' cell)` for the same map and
   cell.

## Failure gate

The known theorem `affineSheetNSRSSkeleton_normalGram_eq_one` concerns the
residual normal restriction.  The local area formula contains the derivative
of the selected local inverse restricted to the tangent block.  These are
different linear maps.  The normal theorem must not be used as the tangent
Jacobian theorem.

The selected local inverse is specified through local agreement with the
strict-IFT chart; outside that certified neighbourhood it is an extension.
Any unit-Jacobian theorem must therefore either retain source/local-agreement
data or be restricted to the certified ball.
