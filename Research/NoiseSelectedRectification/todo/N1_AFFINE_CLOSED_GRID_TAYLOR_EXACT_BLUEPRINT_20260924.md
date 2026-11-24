# N1 affine exact closed-grid Taylor selector — blueprint (2026-09-24)

**State:** passed scoped selector atom; global (G_q) budget remains open.

## Exact Lean output

For every ambient affine-sheet point `x`, establish:

```text
residualTaylorError(affineSheetNSRSSkeleton, x, z) = 0,
IsClosedIntegerTaylorCertificate(..., x, 0),
canonicalClosedTaylorCertificateIndex(..., x) = 0,
canonicalClosedTaylorWindow(..., x) = 1,
canonicalClosedTaylorRemainder(..., x) = 1.
```

## Method

The literal forward map is a continuous linear map.  Its derivative is the
same map, so the residual Taylor difference cancels by linearity.  The index
zero closed-ball certificate then bounds the canonical `Nat.find` selector;
nonnegativity makes the bound an equality.

## Remaining producer obligations

This does not evaluate the distinct `gluedPivotDerivativeCramerScale`, the
`normalGram` denominator, or their behaviour on the horizontal Hausdorff
sheet.  A budget producer must still derive a uniform positive lower scale,
an upper Gaussian majorant for the **exact** closed-grid integrand, and a
registered horizontal-sheet Hausdorff-to-real integral transport.
