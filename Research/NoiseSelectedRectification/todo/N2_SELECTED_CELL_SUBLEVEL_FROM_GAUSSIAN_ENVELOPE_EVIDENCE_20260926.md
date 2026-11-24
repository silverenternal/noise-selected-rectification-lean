# Actual selected-cell sublevel power from the whole-image Gaussian envelope

`N2SelectedCellSublevelFromGaussianEnvelope20260926.lean` applies the
same-region Gaussian-to-sublevel converse to the already proved **entire
actual selected physical cell** likelihood bound. Every selected cell has a
residual-sublevel bound at its own derivative rank. More strongly, the module
defines `selectedCellExplicitSublevelCharge` and proves

```text
mu.real(cell_n ∩ {‖residual‖ ≤ t})
  ≤ selectedCellExplicitSublevelCharge(n) · t^(rank_n),   t>0.
```

The coefficient is nonnegative and consists exactly of `exp(1/2)` times the
whole-image inverse-COV Gaussian coefficient: linear-product Haar factor,
reciprocal selected determinant floor, Gaussian-prior normalizing constant,
`exp(‖base_n‖²/2)`, and full normal/tangent Gaussian integrals. It is
derived from `F`, its selected coordinates, and the stated probability
prior; no arbitrary local `K_n` is used in the explicit theorem.

Composing this local estimate with the previously checked charge assembly
gives a **conditional** exact-likelihood tail when (i) a common `q` is no
larger than every selected normal rank and (ii) the ENNReal sum of these
specific explicit coefficients is finite. This pins down one exact possible
exit test; it does **not** prove condition (ii), nor compare this coefficient
with the intrinsic same-allocation owner `G_q` charge. The coefficient's
centre and reciprocal-determinant factors can grow, so generic N2 remains
open. The actual selected allocation still requires explicit `hnonescape`.

Focused replay from the repository root:

```sh
lake env lean Research/NoiseSelectedRectification/N2SelectedCellSublevelFromGaussianEnvelope20260926.lean
```

All four printed declarations pass with only `propext`,
`Classical.choice`, and `Quot.sound`.

Subsequent audit: `N2WholeTangentChargeLowerBound20260927` proves these
explicit coefficients cannot be summable whenever the selected product
Haar factors have a uniform positive lower bound. That premise has not
been proved for the literal affine canonical selector. See
`N2_WHOLE_TANGENT_CHARGE_LOWER_BOUND_EVIDENCE_20260927.md`.
