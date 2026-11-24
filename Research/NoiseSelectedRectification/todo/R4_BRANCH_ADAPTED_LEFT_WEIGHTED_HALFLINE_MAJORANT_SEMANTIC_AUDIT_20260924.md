# R4 display-(13) left weighted-halfline majorant semantic audit

Date: 2026-09-24

`R4BranchAdaptedLeftWeightedHalflineMajorantAtom20260924.lean` has exactly
two public declarations.

| Declaration | Verified scope |
| --- | --- |
| `nearestContact_rpow_mul_h_le_leftWeightedMajorant` | On `y≤L/2` and `L>0`, the literal `twoContactDistance L y ^ α * h m n L y` is bounded by the zero-contact weight times the frozen-remote exponential. |
| `scaled_nearestContact_rpow_mul_h_le_leftWeightedTransformedProfile` | For `L>0`, `m>0`, and `u≤L^(n/m)(L/2)`, the scaled weighted kernel is bounded by the fixed profile `|u|^α * leftTransformedMajorant m n u`. |

The first declaration uses the checked left nearest-contact identity and
multiplies the existing kernel majorant by the nonnegative real-power weight.
The second proves `s^α |s⁻¹u|^α=|u|^α` for the positive scale
`s=L^(n/m)`, then invokes the existing exponent cancellation.  `α : Real`
and `n : Nat` are unrestricted in the formal declarations.

Neither declaration invokes measure theory or makes an integral, moment,
integrability, normalizer, relative-ratio, probability, display-(13), or
display-(14) claim.
