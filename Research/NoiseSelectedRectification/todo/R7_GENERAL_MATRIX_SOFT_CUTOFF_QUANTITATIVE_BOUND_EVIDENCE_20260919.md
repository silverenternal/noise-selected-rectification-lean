# R7 general fixed-matrix soft-cutoff quantitative bound (2026-09-19)

`R7GeneralMatrixSoftCutoffQuantitativeBound20260919.lean` is registered in
the lakefile and trusted boundary.

For a finite positive-definite fixed matrix `M` and any selected eigenchannel
`lambda_j > 0`, it proves the explicit estimate

```text
(matrixSoftCutoff s M)^2 ≤ (exp(s) * lambda_j)^(-1).
```

The inverse-Gram specialization applies this to every invertible fixed matrix.
This is a finite quantitative estimate derived from the spectral soft-cutoff
bound.  It does not assert a moving-matrix limit or close the nonlinear
NSR-S/R7 parent gate.

Standalone `lake env lean` validation passed.

Final integrated replay: FlowA 9504 jobs; trusted boundary 12647 declarations;
coverage 370 cited / 854 closure; missing and uncovered both zero. The theorem
is restricted to fixed finite-dimensional positive-definite matrices.
