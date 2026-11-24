# R4 fixed-L normalized weighted-moment envelope semantic audit

Date: 2026-09-24

`R4FixedLNormalizedWeightedMomentEnvelope20260924.lean` exports
`normalized_weightedMoment_le_twoRootFloor_ratio`.

| Item | Audited scope |
| --- | --- |
| Numerator | The literal Lebesgue integral of `twoContactDistance L y ^ α * h m n L y`. |
| Numerator bound | The two fixed-profile **full-line** integrals, each retaining its original branch factor `s⁻¹ * (s⁻¹)^α`. |
| Denominator | The literal `H m n L` and the explicit `twoRootFloor m n L = D`, using the same `m`, `n`, and `L`. |
| Strictness | `twoRootFloor_pos` proves `0 < D`; `H_pos` follows from `D <= H`. Division uses these strict facts. |
| Order | The proof first enlarges the numerator, divides by positive `H`, then replaces `H` in the denominator by the smaller positive `D`. |

The theorem assumes `m>0`, `n>0`, `L>=2`, and `α>=0`; `L>0` is derived
only for the numerator transport.  It evaluates neither fixed-profile
moment.  It makes no uniform-in-`L` assertion, convergence or asymptotic
claim, probability or normalized-law statement, display (13)/(14) claim,
or priority conclusion.
