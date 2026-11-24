# Exact product-Haar normalization: checked evidence

Source: `P2LinearProductHaarNormDet.lean`.
Blueprint: `G2_LINEAR_PRODUCT_HAAR_NORMDET_BLUEPRINT_20260913.md`.

For finite-dimensional real inner-product spaces and
`e : E ≃L[ℝ] WithLp 2 (A × T)`, the existing Haar factor satisfies

`linearProductHaarFactor(e.trans WithLp.prodContinuousLinearEquiv) = normalGramFactor(e)⁻¹`.

This factor was defined from the actual volume pushforward, not selected to
make the answer true. The proof evaluates the checked product-Haar integral
identity on a Gaussian, uses the volume-preserving `WithLp.toLp` map and the
checked rectangular Gaussian formula, and cancels the positive Gaussian
mass after identifying dimensions via `e`.

Norm-determinant multiplicativity gives, for every linear `D` (including
singular `D`),

`factor * |det(D.comp e)| = normalGramFactor D`.

The chain rule gives the derivative version for `Xi ∘ e`. The actual chart
endpoint uses `euclideanRankSelectedProductDerivativeEquiv` and
`euclideanRankSelectedProductCoordinateLocalInverse`; no caller-selected
coordinate equivalence or Jacobian equality is assumed. The strongest
endpoint derives a positive owned Euclidean ball from clean compatibility,
literal stratum ownership and a stratum point. It obtains the chart's C1
regularity internally and proves the cancellation at every point of that
ball.

Exported theorems:

- `linearProductHaarFactor_eq_inv_normalGram`
- `haarFactor_mul_abs_det_comp_eq_normalGram`
- `haarFactor_mul_abs_det_fderiv_comp_eq_normalGram`
- `actualInverse_haarFactor_mul_abs_det_eq_normalGram`
- `exists_owned_ball_actualInverse_haarFactor_mul_abs_det_eq_normalGram`

Validation from the Lake root:

```sh
lake env lean Research/NoiseSelectedRectification/P2LinearProductHaarNormDet.lean > Research/NoiseSelectedRectification/todo/G2_LINEAR_PRODUCT_HAAR_NORMDET_CHECK_20260913.log 2>&1
```

Exit code: 0. All five `#print axioms` results are exactly
`[propext, Classical.choice, Quot.sound]`. No `sorry`, new axiom, or admitted
target equality occurs. `git diff --check` passes.

Scope boundary: this removes the ambientization/Haar factor in the physical
rectangle coefficient. The remaining inverse derivative normal Gram still
needs its normal-versus-tangent decomposition and eventual coarea
identification; this node does not assert that those are complete.
