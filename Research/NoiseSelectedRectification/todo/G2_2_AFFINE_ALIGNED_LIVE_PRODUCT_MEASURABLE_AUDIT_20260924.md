# Affine aligned live-product measurability semantic audit (2026-09-24)

| Object | Proof object | Audit |
|---|---|---|
| inverse | selected strict Euclidean local inverse | unchanged |
| centre | `P.R.A...center 0` | unchanged |
| derivative map | selected derivative equivalence `e` | unchanged |
| determinant | `fderiv (Xi ∘ e)` | exact live determinant |
| physical factors | prior Gaussian and residual likelihood at `Xi (e w)` | unchanged |
| product pullback | `e.symm (WithLp.toLp p)` | exact frozen-Haar definition |
| Haar factor | `linearProductHaarFactor` for the same `e` | unchanged |

The measurability proof uses the actual global extension selected by
`localInverse`; it does not redefine the density outside the product cell.
