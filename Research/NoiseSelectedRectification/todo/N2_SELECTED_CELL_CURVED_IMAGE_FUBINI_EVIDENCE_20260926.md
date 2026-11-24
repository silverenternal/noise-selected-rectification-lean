# Actual selected curved-image Fubini (2026-09-26)

`N2SelectedCellCurvedImageFubini20260926.lean` uses the selected base's
derived Euclidean normal × tangent equivalence `L`. For the **actual**
selected chart image `S`, it defines the raw product image `C = L '' S`.
The proof establishes `L ⁻¹' C = S`, measurable and bounded `C`, and
integrability of the projected Gaussian restricted to `C`. It then combines
the derived linear-product Haar factor with product Fubini to prove
`selectedCell_projectedGaussianIntegral_eq_iterated_indicator`:

```text
∫_S projectedGaussian_ε(w) dw
  = Haar(L) × ∫ normal a, ∫ tangent t,
      1_C(a,t) exp(-‖a-a₀‖²/(2ε²)).
```

`selectedCell_likelihood_le_iterated_projectedGaussian` composes this exact
formula with the true whole-cell physical Gaussian-prior likelihood bound.
It has no caller-supplied measurability or integrability hypothesis and does
not replace the curved set by a product rectangle.

This closes the fixed-cell coordinate/Fubini transport. The later
`N2SelectedCellRankPowerFromCurvedImage20260926` theorem bounds the tangent
sections for each fixed cell by a finite compact-projection volume and
derives the normal-rank power. The cell-dependent reciprocal determinant
floor and tangent volumes still need a geometry-derived **weighted countable**
budget. No uniform physical tail or posterior limit is asserted.

Focused `lake env lean Research/NoiseSelectedRectification/N2SelectedCellCurvedImageFubini20260926.lean`
exited 0. Both printed theorems use only `propext`, `Classical.choice`, and
`Quot.sound`.
