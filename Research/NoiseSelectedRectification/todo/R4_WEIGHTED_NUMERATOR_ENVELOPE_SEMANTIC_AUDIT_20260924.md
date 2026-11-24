# R4 weighted numerator envelope semantic audit

Date: 2026-09-24

`R4WeightedNumeratorEnvelope20260924.lean` exports
`integral_nearestContact_rpow_mul_h_le_weightedProfileEnvelope`.

| Item | Verified object |
| --- | --- |
| Source measure | Lebesgue `volume` on `ℝ` for the same literal function `y ↦ d_L(y)^α h m n L y` throughout. |
| Exact partition | `Iic(L/2)` and `Ioi(L/2)`, with the midpoint only in the former. |
| Right comparison | `∫_{Ioi(L/2)} f ≤ ∫_{Ici(L/2)} f`, obtained from `Ioi⊆Ici`, global integrability, and pointwise `0≤f`. |
| Left target | The existing transported left profile on `Iic(leftPowerScale L m n * (L/2))`. |
| Right target | The existing translated-and-dilated right profile on `Ici(rightPowerScale L m n * (L/2-L))`. |

The theorem uses the concrete global weighted-integrability range `L>0`,
`m>0`, `n>0`, and `α≥0`. It makes no statement about an equality between the
strict and closed right carriers, no fixed-profile integral evaluation, and
no normalizer comparison, division, normalized moment, display (13)/(14),
probability, TV, or asymptotic result.
