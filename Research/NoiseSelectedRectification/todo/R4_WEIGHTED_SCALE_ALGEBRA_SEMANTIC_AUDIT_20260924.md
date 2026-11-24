# R4 weighted scale algebra semantic audit

Date: 2026-09-24

`R4BranchAdaptedWeightedScaleAlgebraAtom20260924.lean` exports one generic
positive-base `Real.rpow` identity and two R4 scale specializations:

| Declaration | Exact conclusion |
| --- | --- |
| `inv_mul_inv_rpow_eq_rpow_neg_one_add_mul` | `(L^q)⁻¹ * ((L^q)⁻¹)^α = L^(-(1+α)*q)` for `L>0` |
| `leftPowerScale_inv_mul_inv_rpow` | the left factor is `L^(-(1+α)*(n/m))` |
| `rightPowerScale_inv_mul_inv_rpow` | the right factor is `L^(-(1+α)*(m/n))` |

The left and right declarations require only `L>0`.  They intentionally do
not assume positive orders because no order positivity is needed for these
equalities: division by zero remains a defined real operation in Lean.  This
does not weaken downstream analytic results, whose integrability and
coordinate-transport hypotheses may still require positive active orders.

The module neither introduces a branch integral nor rewrites one.  It does
not establish display (13), a normalized bound, or any asymptotic conclusion.
