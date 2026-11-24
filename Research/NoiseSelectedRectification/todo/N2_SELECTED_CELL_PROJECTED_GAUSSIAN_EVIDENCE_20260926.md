# Selected whole-cell projected Gaussian domination (2026-09-26)

`N2SelectedCellProjectedGaussian20260926.lean` uses the **actual** promoted
cell image and its selected topological inverse. It proves that every image
coordinate converts to a point of the Euclidean product chart target. The
partial-chart right inverse then identifies the first Euclidean coordinate
with the derivative-range projection of the genuine forward residual.
Contractivity of the orthogonal projection gives
`selectedCell_normal_displacement_le_residual` and, for every ε>0,
`selectedCell_residualGaussianLikelihood_le_projectedGaussian`.

The same file combines this true likelihood bound, Gaussian prior weight ≤1,
and the canonical determinant floor to prove
`selectedCell_inverseCOV_integrand_le_projectedGaussian` on the entire
selected chart image. Its right side is a centred normal Gaussian multiplied
by `prior.normalizingConstant * c_n⁻¹`; the constant has **no ε dependence**.
No strict Euclidean `Xi` agreement, smaller window, or substitute physical
cell appears in the theorem.

This file proves pointwise whole-cell domination. The later
`N2SelectedCellIntegratedGaussian20260926` and
`N2SelectedCellCurvedImageFubini20260926` files now supply its real
set-integral and exact curved-image Fubini consumers. The weighted countable
budget for `c_n⁻¹` or a sharper live-Gram comparison with N1 cross-cell
`G_q` charge remains open. No common physical tail or posterior limit follows.

Focused `lake env lean Research/NoiseSelectedRectification/N2SelectedCellProjectedGaussian20260926.lean`
exited 0. Both printed end theorems use only `propext`, `Classical.choice`,
and `Quot.sound`.
