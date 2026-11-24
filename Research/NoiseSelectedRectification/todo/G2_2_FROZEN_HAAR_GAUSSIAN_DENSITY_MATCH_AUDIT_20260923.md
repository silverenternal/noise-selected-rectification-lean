# G2-2 frozen Haar / live Gaussian-density match — 2026-09-23

## Registered object

`G2_2FrozenHaarGaussianDensityMatch20260923.lean` proves the exact finite-dimensional density rewrite needed to use the already-derived frozen rank-selected weighted COV. If `e` is the frozen Euclidean rank-selected derivative, `H` its `linearProductHaarFactor`, `rho` the complete live Euclidean inverse-COV density, and `T w = WithLp.ofLp (e w)`, then

```lean
frozenHaarPulledProductDensity e rho p = H * rho (e.symm (WithLp.toLp p))
H⁻¹ * frozenHaarPulledProductDensity e rho (T w) = rho w.
```

The module specializes `rho` to the inverse-COV determinant times prior and residual Gaussian likelihood. It composes the identity with `nsrs_frozenDerivative_global_weighted_productCOV` and refined C¹ physical-to-Euclidean COV. The resulting `lintegral_refinedSubcell_gaussianPhysical_eq_frozenHaarProduct` removes independent `J`, global-pushforward, and on-cell density-equality assumptions. It retains refined source/window/C¹ and integrability assumptions, Borel-cell assumptions, and measurability of the pulled product density.

## Scope

The result identifies physical Gaussian mass with an integral of an explicit density against literal `volume.prod volume` on the canonical child. The frozen measure calibration is derived from the actual frozen linear map.

The product density still contains the nonlinear local-inverse Jacobian, prior, and likelihood. It need not factor into normal and tangent terms; it supplies no normal-cylinder, product-envelope, slice-charge, or tail estimate. Global measurability of this pulled density is not yet discharged from local C¹ data. G2-2 remains `in_progress`.

It also rules out a false shortcut: the constant frozen Haar density is not the live inverse-COV Jacobian. The correct relation is the displayed density rewrite.

## Focused validation

```sh
lake env lean Research/NoiseSelectedRectification/G2_2FrozenHaarGaussianDensityMatch20260923.lean
```

passed. The three exported theorem reports contain only `propext`, `Classical.choice`, and `Quot.sound`.
