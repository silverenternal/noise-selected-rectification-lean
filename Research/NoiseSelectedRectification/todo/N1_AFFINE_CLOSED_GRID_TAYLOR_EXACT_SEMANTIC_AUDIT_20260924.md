# N1 affine exact closed-grid Taylor selector — semantic audit (2026-09-24)

## Object alignment

Every theorem uses the literal `affineSheetNSRSSkeleton` and the precise
closed-grid selector
`hasClosedIntegerTaylorCertificates_of_contDiff affineSheetNSRSSkeleton
 affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1`.
No auxiliary Taylor radius, alternate remainder field, chart, or allocation is
introduced.

## What is proved

The Taylor part of the actual `closedGridDerivedIntrinsicGqIntegrand` is
completely evaluated: its least index is zero, its canonical window is one,
and its canonical remainder is one everywhere in the ambient plane.

## Non-promotion boundary

The integrand also contains the separately defined glued finite-pivot Cramer
scale and frame-free normal-Gram factor.  The new selector evaluation gives no
constant or lower bound for either object, no pointwise Gaussian majorant, and
no horizontal `euclideanHausdorffMeasure 1` integration formula.  Consequently
it proves neither `HasClosedGridIntrinsicGqBudget` nor intrinsic-measure
finiteness, cross-indexed charge finiteness without the existing hypothesis,
coarea, tail, posterior, or NSR-S conclusion.

The earliest remaining typed interface is an affine evaluation or uniform
lower bound for `gluedPivotDerivativeCramerScale affineSheetPlaneForward` and
`affineSheetNSRSSkeleton.normalGram`, with equality to the same fields as they
occur in `closedGridDerivedIntrinsicGqIntegrand`.
