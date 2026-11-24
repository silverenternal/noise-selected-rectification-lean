# R7 scalar square Gaussian coordinate evidence — 2026-09-23

| Item | Kernel-checked statement | Scope |
|---|---|---|
| Positive square COV | `integral_Ioi_comp_square_eq_squareCoordinate` | Arbitrary real scalar integrand, only `x,t > 0` |
| Gaussian COV | `integral_Ioi_gaussian_comp_square_eq_squareCoordinate` | Gaussian integrand `exp (-b x²)` |
| Positive mass | `squareCoordinate_gaussian_mass` | `0 < b`, mass `sqrt (pi / b) / 2` |
| Negative mass | `negative_branch_gaussian_mass` | Reflection equality of the negative scalar branch |

The Jacobian is defined literally as `(2 * Real.sqrt t)⁻¹`. The proof calls
`MeasureTheory.integral_comp_rpow_Ioi`, so the factor is not assumed.

Verification on 2026-09-23:

```sh
lake env lean Research/NoiseSelectedRectification/R7ScalarSquareGaussianCoordinate20260923.lean
lake build Research.NoiseSelectedRectification.R7ScalarSquareGaussianCoordinate20260923
rg -n '\\bsorry\\b|sorryAx' Research/NoiseSelectedRectification/R7ScalarSquareGaussianCoordinate20260923.lean
```

All passed. The target build replayed 8,768 jobs. Every printed axiom report
contains only `propext`, `Classical.choice`, and `Quot.sound`.
