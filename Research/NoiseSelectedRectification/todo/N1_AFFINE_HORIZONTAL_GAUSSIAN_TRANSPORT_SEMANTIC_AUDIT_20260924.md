# N1 affine horizontal Gaussian transport — semantic audit (2026-09-24)

## Alignment

The target measure is exactly
`(euclideanHausdorffMeasure 1 : Measure (NSRSAmbient 2)).restrict affineSheetNSRSSkeleton.zeroFibre`.
The integrand is exactly `affineSheetNSRSSkeleton.gaussianWeight`; the source
coordinate is related by a proved isometry and exact range identity.

## Passed result

The source Gaussian is Lebesgue integrable and its map-measure transport is
integrable on the literal affine zero fibre with restricted intrinsic measure.

## Non-promotion boundary

No theorem bounds the full `closedGridDerivedIntrinsicGqIntegrand`; the
Cramer-scale factor has only a lower bound here, not a matching upper
domination, and no product identity for all live factors is proved. This is
not `HasClosedGridIntrinsicGqBudget`, intrinsic finiteness without its explicit
budget premise, slice charge, coarea, tail, posterior, or NSR-S.
