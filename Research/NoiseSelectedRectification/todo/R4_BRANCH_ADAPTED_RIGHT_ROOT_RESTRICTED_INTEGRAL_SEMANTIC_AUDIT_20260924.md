# R4 right-root restricted-integral semantic audit

Date: 2026-09-24

`R4BranchAdaptedRightRootRestrictedIntegralAtom20260924.lean` proves a lower
bound for the literal kernel restricted only to the window centred at the
right contact `L`.

| Declaration | Verified statement |
| --- | --- |
| `integral_const_rightRootWindow` | For `L>0`, the restricted integral of a constant over `Icc (L-r_R) (L+r_R)` is exactly `c * (2*r_R)`. |
| `rightRootWindow_restrictedIntegral_lower` | For `0<m`, `0<n`, `L≥2`, the right-window kernel integral is at least `exp (-(3/2)^(2m)/2) * (2*r_R)`. |
| `rightRootWindow_restrictedIntegral_pos` | The same restricted kernel integral is strictly positive. |

The proof uses `rightRootWindow_kernel_lower` for the floor and
`integrable_h` only to establish integrability under the restricted measure.
Its interval endpoints are literally `L-r_R` and `L+r_R`, and the displayed
length remains `2*r_R`; the exponent is `2m`, as required by the remote left
contact factor.  No left-root namespace is imported.  No disjoint-window
union, whole-line normalizer lower bound, moment estimate, display-(13), or
probability assertion is present.
