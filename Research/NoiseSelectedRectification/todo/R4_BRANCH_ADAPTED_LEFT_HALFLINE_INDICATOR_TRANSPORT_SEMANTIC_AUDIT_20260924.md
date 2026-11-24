# R4 left-halfline indicator transport semantic audit

Date: 2026-09-24

`R4BranchAdaptedLeftHalflineIndicatorTransportAtom20260924.lean` has two
public declarations.

| Declaration | Verified statement |
| --- | --- |
| `scaled_h_le_leftTransformedMajorant` | on `Iic (L^(n/m)*(L/2))`, the actual scaled kernel is bounded by `exp(-u^(2m)/(2*2^(2n)))` |
| `indicator_scaled_h_le_indicator_leftTransformedMajorant` | the same comparison after multiplication by the exact transported left-halfline indicator |
| `integrableOn_leftTransformedMajorant_Iio` | reflection transports the registered positive-ray profile integrability to `Iio 0` |
| `integrableOn_leftTransformedMajorant_Iic` | the profile is integrable on `Iic a` for every `a≥0`, by negative ray plus compact interval |
| `integral_Iic_h_le_leftTransformedMajorant` | the actual left-halfline kernel integral is bounded by the scaled transformed-profile integral |

Both retain the literal order-dependent scale `L^(n/m)`, exponent `2*m` at
the left contact, and frozen exponent `2*n` at the remote contact.  The
proof composes the prior halfline membership transport, the actual-kernel
majorant, and the exact scale cancellation.

The final inequality applies `integral_mono_ae` only after proving
integrability on the full transported target, then rewrites the source with
the registered exact `Iic` dilation formula and positive Jacobian `s⁻¹`.
It proves no evaluation of that profile integral, right-halfline estimate,
normalizer bound, display (13), or display (14).
