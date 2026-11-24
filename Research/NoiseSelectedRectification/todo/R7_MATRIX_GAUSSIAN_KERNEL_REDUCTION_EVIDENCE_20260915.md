# R7 matrix Gaussian-kernel reduction

Date: 2026-09-15

Status: **kernel-checked finite-dimensional analytic atom.**

`R7MatrixGaussianKernelReduction.lean` proves the pointwise fixed-matrix
reduction `|A x|^2 = x^T(A^T A)x`, rewrites the unnormalised Gaussian kernel
in that Gram form, and derives a soft-cutoff upper bound from an explicitly
supplied coercive Gram lower bound.  It also proves Gram-energy
nonnegativity without invertibility.

This advances the R7 static anisotropic polynomial-phase blueprint from
determinant algebra to the actual Gaussian exponent.  It does not prove a
matrix Gaussian integration formula, derive coercivity from invertibility,
or establish normalizer asymptotics or total variation.

```sh
lake build Research.NoiseSelectedRectification.R7MatrixGaussianKernelReduction
lake env lean scripts/NSRTrustedBoundary.lean
```
