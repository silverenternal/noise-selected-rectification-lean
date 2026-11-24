# R4 display-(13) right-halfline weighted-majorant semantic audit

Date: 2026-09-24

`R4BranchAdaptedRightHalflineWeightedMajorantAtom20260924.lean` contains two
pointwise declarations.

| Declaration | Verified statement |
| --- | --- |
| `twoContactDistance_eq_abs_sub_on_right` | for `0 < L` and `L/2 ≤ y`, the literal nearest distance `min(|y|,|y-L|)` is `|y-L|` |
| `weighted_h_le_right_halfline_majorant` | for every real `α` on that halfline, `d_L(y)^α h m n L y` is bounded by `|y-L|^α exp(-((y-L)^(2n)(L/2)^(2m)/2))` |

The first proof keeps the midpoint tie by proving the weak inequality
`|y-L| ≤ |y|`.  The second proof invokes the already checked right kernel
majorant and multiplies by the nonnegative real power of that literal distance.
The order swap remains visible in the result: `2*n` is the right displacement
power and `2*m` is the frozen left-contact power.

No declaration uses a measure, an integral, an `Integrable` premise or
conclusion, a global moment comparison, a normalizer, or display (13)/(14).
