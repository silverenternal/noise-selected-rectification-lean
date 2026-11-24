# R4 branch-adapted left-halfline transport semantic audit

Date: 2026-09-24

`R4BranchAdaptedLeftHalflineTransportAtom20260924.lean` supplies actual
Lebesgue integral transport, rather than only a pointwise coordinate algebra.

| Declaration | Verified statement |
| --- | --- |
| `inv_mul_mem_Iic_iff` | `u ↦ s⁻¹u` maps `Iic (s*a)` exactly to `Iic a` when `s>0` |
| `indicator_comp_inv_mul_eq_indicator` | the restricted integrand is the transformed indicator pointwise |
| `integral_Iic_comp_inv_mul` | the exact restricted Lebesgue integral equality, with Jacobian `s⁻¹` |
| `leftPowerScale_pos` | `L^(n/m)` is positive for `L>0` |
| `integral_Iic_comp_leftPowerScale` | the previous equality at `a=L/2` and the R4 contact-order scale |
| `leftPowerScale_pow` | the scale power is exactly `L^(2n)` for positive `m` |

The proof uses `Measure.integral_comp_mul_left` on an indicator and therefore
does not hide an `Integrable` or `IntegrableOn` premise.  It proves neither a
bound for the transformed majorant nor its profile integrability, lower
normalizer mass, the right-halfline term, display (13), or display (14).
