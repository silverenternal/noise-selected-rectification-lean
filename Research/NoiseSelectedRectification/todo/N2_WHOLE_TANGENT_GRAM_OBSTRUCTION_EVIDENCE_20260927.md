# Whole-tangent charge obstruction in product-Gram coordinates

`N2WholeTangentGramObstruction20260927.lean` combines the proved identity
`linearProductHaarFactor(L_n) = (normalGramFactor(e_n))⁻¹` with the existing
whole-tangent charge lower bound. It proves:

```text
M > 0 and (∀ n, normalGramFactor(e_n) ≤ M)
  ⇒ ∑' n, ENNReal.ofReal (selectedCellExplicitSublevelCharge n) = ∞.
```

Here `e_n` is the **complete** Euclidean rank-selected product derivative at
the literal selected base point. This general theorem retains `hnonescape`,
a nonempty zero fibre, and Gaussian-prior compatibility. The module then
proves `normalGramFactor(e_x) = data.normalGram x` at every point. Therefore
an F-side intrinsic Gram ceiling at the actual selected bases suffices for
divergence, and a uniform `dF` operator bound there gives such a ceiling
with the ambient-dimension power. It also
uses the existing product-derivative determinant identity and the proved
affine intrinsic normal Gram `=1` to establish
`affine_complete_productDerivative_normalGram_eq_one` at every affine base
point and the corresponding complete product-Haar factor `=1`. Its actual selected-cell caller proves
`affine_explicitSublevelCharges_tsum_eq_top`, conditional on the explicit
affine `hnonescape` and the supplied Gaussian-compatible prior. No
selected-chart Jacobian substitution or selected-base equality is assumed.

This retires direct summation of the crude full-tangent coefficients for
the conditional literal affine allocation. It does not imply divergence of
the true cell likelihoods, invalidate the proved affine common-frame
product-tail bound, or supply the sharper physical occupancy charge needed
by generic nonlinear N2.

Focused replay:

```sh
lake env lean Research/NoiseSelectedRectification/N2WholeTangentGramObstruction20260927.lean
```

All seven printed theorems use only `propext`, `Classical.choice`, and
`Quot.sound`.
