# R4 right weighted-halfline integral transport semantic audit

Date: 2026-09-24

`R4BranchAdaptedRightWeightedHalflineIntegralTransportAtom20260924.lean` has
two public declarations.

| Declaration | Verified scope |
| --- | --- |
| `integrableOn_rightWeightedTransformedProfile_Ici` | For `n>0`, `α≥0`, and `a≤0`, the fixed right profile is integrable under `volume.restrict (Ici a)`. |
| `integral_Ici_nearestContact_rpow_mul_h_le_rightWeightedTransformedProfile` | For `L>0`, `n>0`, and `α≥0`, the literal weighted kernel on `Ici(L/2)` is bounded by the fixed right profile on `Ici(s*(L/2-L))`, with exact `s⁻¹*(s⁻¹)^α` and `s=rightPowerScale L m n`. |

The second theorem first translates by `L`, then applies the positive dilation.
Its endpoint is therefore `s*(L/2-L)`, not a left-halfline endpoint.  The
pointwise input is the right weighted majorant; the scale identity uses the
right-root order `n` and frozen left-root order `m`.  The profile extension to
`Ici a` joins its existing `Ioi 0` integrability with the compact interval
`Icc a 0`.

There is no left/right reassembly, whole-line or normalized moment bound,
normalizer comparison, or display-(13)/(14) conclusion.
