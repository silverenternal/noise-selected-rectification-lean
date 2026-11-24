# N1 affine Cramer-scale and normal-Gram calibration — semantic audit (2026-09-24)

## Object alignment

The theorems use literal `affineSheetPlaneForward`, `affineSheetNSRSSkeleton.normalGram`, and `gluedPivotDerivativeCramerScale` from the live closed-grid integrand. No product-coordinate surrogate, selected chart, or replacement scale is introduced.

## Passed scope

The actual derivative-defined normal space is the vertical Euclidean line. Its normal restriction maps its unit vector to `scalarToLine 1`, so normal Gram equals one. Each actual Borel pivot has one index; its explicit Cramer left-inverse mass is at most one; therefore the globally glued Cramer scale is at least one half.

## Non-promotion boundary

There is still no horizontal `euclideanHausdorffMeasure 1` Gaussian integration or integrable upper bound for the complete closed-grid `G_q` integrand. This does not establish the global intrinsic budget, finite charge without that premise, coarea, tail, posterior, PDE, OU, or NSR-S.
