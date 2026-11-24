# R7 general fixed-matrix soft-cutoff tail vanishing (2026-09-19)

`R7GeneralMatrixSoftCutoffTailVanishing20260919.lean` is registered in the
lakefile and trusted boundary.

For a fixed positive-definite finite matrix `M`, any precision sequence
`s k → +∞` forces the squared determinant soft cutoff to vanish:

```text
Tendsto (fun k => (matrixSoftCutoff (s k) M)^2) atTop (𝓝 0).
```

The proof combines the reciprocal-exponential channel bound with squeeze and
the positive spectral eigenchannel.  An inverse-Gram specialization is proved
for every fixed invertible matrix.  This is a conditional finite-matrix tail
result; it does not claim a moving/nonlinear NSR-S limit or close R7.

Standalone `lake env lean` validation passed.

Final integrated replay: FlowA 9506 jobs; trusted boundary 12650 declarations;
coverage 372 cited / 856 closure; missing and uncovered both zero. The result
is restricted to fixed finite-dimensional positive-definite matrices.
