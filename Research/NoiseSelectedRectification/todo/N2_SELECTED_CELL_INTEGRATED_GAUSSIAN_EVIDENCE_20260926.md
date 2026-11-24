# Whole-cell integrated projected Gaussian bound (2026-09-26)

`N2SelectedCellIntegratedGaussian20260926.lean` upgrades the preceding
pointwise bound to an actual real set-integral inequality. For every literal
promoted disjointified cell, Gaussian-compatible prior, and ε>0,
`selectedCell_likelihood_le_projectedGaussianIntegral` bounds the **true
physical prior likelihood mass** by

```text
(prior.normalizingConstant / c_n)
  × ∫_{selectedCellChartImage_n} projectedNormalGaussian_ε(w) dw.
```

Here `c_n>0` is the canonical determinant floor of that exact cell. The
proof establishes measurable bounded chart image, finite image volume,
continuity of the selected COV density on the image, nonvanishing of the
live determinant there, integrability of both real integrands, pointwise
domination, and the previously proved exact whole-cell inverse COV. No
integrability premise or substitute cell is added to the theorem statement.

This is a finite-noise **fixed-cell** bound. The later
`N2SelectedCellCurvedImageFubini20260926` file supplies the exact Euclidean
product/Fubini formula while retaining the curved-image indicator. Bounding
its tangent sections and obtaining a weighted countable bound for the
cell-dependent `c_n⁻¹` coefficients, or a sharper live-Gram comparison with
N1 `G_q` charges, remain open. This is not a common physical tail, cell
asymptotic, or posterior theorem.

Focused `lake env lean Research/NoiseSelectedRectification/N2SelectedCellIntegratedGaussian20260926.lean`
exited 0. `#print axioms` for the mass bound reports only `propext`,
`Classical.choice`, and `Quot.sound`.
