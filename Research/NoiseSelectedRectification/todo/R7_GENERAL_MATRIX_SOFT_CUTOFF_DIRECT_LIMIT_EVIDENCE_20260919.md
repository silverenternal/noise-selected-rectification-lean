# R7 direct fixed-matrix soft-cutoff limit (2026-09-19)

`R7GeneralMatrixSoftCutoffDirectLimit20260919.lean` composes the positive-side
determinant rearrangement with an at-top precision sequence.

For a fixed positive-definite finite matrix `M` with positive dimension and
`s k → +∞`, it proves the direct (unsquared) limit

```text
Tendsto (fun k => matrixSoftCutoff (s k) M) atTop (𝓝 0).
```

The proof uses the explicit bound
`matrixSoftCutoff s M ≤ |det M|^(-1/2) exp(-card(n)*s/2)` and squeeze.  The
inverse-Gram specialization applies to every fixed invertible matrix of
positive finite dimension.  The positive-dimension hypothesis is explicit;
the zero-dimensional case is not silently included.

This remains fixed-matrix finite-dimensional evidence and does not close a
moving/nonlinear NSR-S limit.

Final integrated replay: FlowA 9513 jobs; trusted boundary 12675 declarations;
coverage 379 cited / 863 closure; missing and uncovered both zero. The theorem
requires fixed finite-dimensional positive-definite matrices and positive
cardinality.
