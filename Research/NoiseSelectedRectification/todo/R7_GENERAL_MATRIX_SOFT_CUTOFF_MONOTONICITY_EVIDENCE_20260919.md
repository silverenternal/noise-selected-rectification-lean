# R7 general fixed-matrix soft-cutoff monotonicity (2026-09-19)

`R7GeneralMatrixSoftCutoffMonotonicity20260919.lean` is registered in the
lakefile and trusted boundary.

For every finite positive-semidefinite real matrix `M`, the coordinate-free
determinant soft cutoff

```text
matrixSoftCutoff s M = det(I + exp(s) M)^(-1/2)
```

is antitone in log-precision: `s ≤ t` implies
`matrixSoftCutoff t M ≤ matrixSoftCutoff s M`.  The proof uses the existing
spectral determinant factorization and a kernel-checked scalar channel
monotonicity lemma.  The inverse-Gram specialization applies this to every
invertible fixed matrix without selecting diagonal coordinates.

This is a finite-dimensional fixed-matrix soft-cutoff atom.  It does not
address a moving/nonlinear matrix field or close the general NSR-S/R7 gate.

Standalone `lake env lean` validation passed.

Final integrated replay: FlowA 9500 jobs; trusted boundary 12641 declarations;
coverage 366 cited / 850 closure; missing and uncovered both zero. The result is
restricted to fixed finite-dimensional PSD matrices.

Final integrated replay after subsequent G2-3 registration: FlowA 9502 jobs;
trusted boundary 12644 declarations; coverage 368 cited / 852 closure; missing
and uncovered both zero.
