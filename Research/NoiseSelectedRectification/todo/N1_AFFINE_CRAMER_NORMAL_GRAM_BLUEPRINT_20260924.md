# N1 affine Cramer-scale and normal-Gram calibration — blueprint (2026-09-24)

## Exact target

For literal `affineSheetNSRSSkeleton`, evaluate the two derivative fields in `closedGridDerivedIntrinsicGqIntegrand`: `normalGram = 1` and `1/2 ≤ gluedPivotDerivativeCramerScale`.

## Method and failure gate

Use the actual Euclidean derivative, its horizontal kernel and vertical derivative-defined normal line. Construct that line’s orthonormal basis, compute its one-dimensional Gram, then evaluate the explicit finite-pivot adjugate-over-determinant row on its actual Borel cell. Generic positivity alone does not pass: the required output is uniform. No horizontal Hausdorff/Gaussian integration is attempted.
