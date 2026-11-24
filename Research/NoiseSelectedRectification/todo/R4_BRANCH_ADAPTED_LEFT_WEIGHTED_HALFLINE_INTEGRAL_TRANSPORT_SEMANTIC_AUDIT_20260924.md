# R4 left weighted-halfline integral transport semantic audit

Date: 2026-09-24

`R4BranchAdaptedLeftWeightedHalflineIntegralTransportAtom20260924.lean` has
two public declarations.

| Declaration | Verified scope |
| --- | --- |
| `integrableOn_leftWeightedTransformedProfile_Iic` | For `m>0`, `α≥0`, `a≥0`, the literal weighted fixed profile is integrable under `volume.restrict (Iic a)`. |
| `integral_Iic_nearestContact_rpow_mul_h_le_leftWeightedTransformedProfile` | For `L>0`, `m>0`, `α≥0`, the weighted kernel under `volume.restrict (Iic (L/2))` is bounded by the same profile under `volume.restrict (Iic (s*(L/2)))`, with exact `s⁻¹*(s⁻¹)^α`. |

The second theorem uses the existing `Iic` COV, the registered scaled weighted
pointwise comparison, and `integral_mono_ae` under the literal restricted
measures. `Real.inv_rpow hs.le α` establishes `(s⁻¹)^α = (s^α)⁻¹`; `α≥0` is
needed only for continuity at zero and profile integrability.

There is no right-halfline result, whole-line or normalized moment bound,
normalizer comparison, or display-(13)/(14) conclusion.
