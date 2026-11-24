# Actual selected inverse: unconditional normal Gram (2026-09-26)

`N2SelectedCellIntrinsicInverseGram20260926.lean` defines the genuine
selected physical inverse after conversion to the Euclidean normal × tangent
coordinates of its canonical base. At every point of the **actual selected
chart image**, `haarFactor_mul_selectedCellInverseJacobian_eq_selectedNormalGram`
proves that the fixed linear-product Haar factor times the live reciprocal
selected Jacobian equals the normal Gram of this Euclidean-coordinate
selected inverse. The proof uses the verified C¹ regularity of the selected
inverse and the general linear Haar/determinant identity. It has no strict
Euclidean IFT inverse germ premise.

This improves the geometry of the selected inverse but does not identify its
off-fibre normal Gram with the N1 `euclideanRankSelectedProductCoordinateLocalInverse`
Gram used by the F-side `G_q` budget. It also does not prove normal-coordinate
domain Fubini, ε-uniform distortion, summable cell constants, or a physical
posterior tail. Those remain active analytic gates.

Focused `lake env lean Research/NoiseSelectedRectification/N2SelectedCellIntrinsicInverseGram20260926.lean`
exited 0. `#print axioms` reports only `propext`, `Classical.choice`, and
`Quot.sound` for the theorem.
