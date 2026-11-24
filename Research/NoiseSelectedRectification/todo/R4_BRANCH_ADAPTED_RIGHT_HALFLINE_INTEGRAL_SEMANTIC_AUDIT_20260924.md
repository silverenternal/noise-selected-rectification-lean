# R4 branch-adapted right-halfline integral semantic audit

Date: 2026-09-24

`R4BranchAdaptedRightHalflineIntegralAtom20260924.lean` registers the actual
right-halfline restricted integral inequality and exact Lebesgue transports.

| Declaration | Verified content |
| --- | --- |
| `integral_Ici_comp_add_right` | Translation sends `Ici a` to `Ici (a-d)` exactly. |
| `integral_Ici_comp_inv_mul` | Positive dilation sends `Ici a` to `Ici (s*a)` with factor `s⁻¹`. |
| `rightPowerScale_pow` | `L^(m/n)` has `2n`-th power `L^(2m)`. |
| `integralOn_h_le_integralOn_rightHalflineMajorant` | The literal kernel is bounded on `Ici (L/2)` by the literal right majorant. |
| `integralOn_rightHalflineMajorant_transport` | The transported endpoint is exactly `Ici (s*(L/2-L))`; the integrand is evaluated at `L+s⁻¹u`. |
| `integralOn_h_le_rightHalflineMajorant_transport` | The same endpoint and Jacobian occur in the actual-kernel upper bound. |

The inequalities are only for `L > 0` and positive contact orders where
needed for integrability.  This module does not join the two halflines or
state display (13).
