# Semantic audit: affine literal budget

`N1AffineClosedGridGqBudget20260924` evaluates the project-defined `closedGridDerivedIntrinsicGqIntegrand`, not the legacy reach/remainder integrand. The Taylor fields, normal Gram, Gaussian, measure, stratum, and Cramer field have the exact skeleton/coordinate types required by that definition.

The Cramer factor is **not** proved equal to a constant. The only used statement is `1/2 <= gluedPivotDerivativeCramerScale affineSheetPlaneForward x`, which gives a valid upper envelope for the same literal field. Consequently the theorem proves finite affine intrinsic budget but does not identify the pointwise density with an exact constant times a Gaussian.

No result here establishes a canonical cell allocation, `sliceCharge`, normal tube, coarea transport, physical tail, posterior statement, or general NSR-S hypothesis.
