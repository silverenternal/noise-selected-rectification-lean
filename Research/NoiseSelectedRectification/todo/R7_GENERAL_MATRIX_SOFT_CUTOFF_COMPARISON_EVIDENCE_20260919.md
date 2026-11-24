# R7 general fixed-matrix soft-cutoff comparison (2026-09-19)

`R7GeneralMatrixSoftCutoffComparison20260919.lean` is registered in the
lakefile and trusted boundary.

For every finite positive-semidefinite fixed matrix `M`, the determinant soft
cutoff is bounded above by each selected nonnegative spectral channel:

```text
matrixSoftCutoff s M ≤ spectralSoftCutoff s (eigenvalue_j M).
```

The inverse-Gram specialization applies this to every invertible fixed
matrix.  This is a finite comparison atom useful for extracting a positive
channel from matrix soft-cutoff estimates.  It is not a moving-matrix or
nonlinear NSR-S limit theorem and does not close R7.

Standalone `lake env lean` validation passed.

Final integrated replay after subsequent G2-3 registration: FlowA 9502 jobs;
trusted boundary 12644 declarations; coverage 368 cited / 852 closure; missing
and uncovered both zero.
