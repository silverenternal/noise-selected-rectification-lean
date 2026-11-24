# R4 fixed weighted-profile full-line moment semantic audit

Date: 2026-09-24

`R4BranchAdaptedFixedWeightedProfileFullLineMoment20260924.lean` exports six
local declarations.

| Declaration family | Exact scope |
| --- | --- |
| `integrable_leftWeightedTransformedProfile` | `leftWeightedTransformedProfile m n α` is integrable on `volume` for `m>0` and `α≥0`; `n` remains unrestricted. |
| `integrable_rightWeightedTransformedProfile` | `rightWeightedTransformedProfile m n α` is integrable on `volume` for `n>0` and `α≥0`; `m` remains unrestricted. |
| `integral_Iic_*_le_full`, `integral_Ici_*_le_full` | For either profile and every `a : ℝ`, its `Iic a` or `Ici a` restricted integral is at most its unevaluated full-line integral under the corresponding branch-order hypothesis. |

The left full-line proof uses the prior `Iic 0` reflected/compact result and
the positive-ray result.  The right proof reflects its positive ray to
`Iio 0`, then joins it with the prior `Ici 0` compact/positive result.  Thus
the branch orders are not exchanged: left decay is controlled by `m`; right
decay is controlled by `n`.

Each restricted inequality uses only pointwise profile nonnegativity,
`integral_mono_measure Measure.restrict_le_self`, and the relevant full-line
integrability theorem.  It contains no value computation for a full-line
integral and no physical-kernel, normalizer, coordinate-transport, or
probability conclusion.
