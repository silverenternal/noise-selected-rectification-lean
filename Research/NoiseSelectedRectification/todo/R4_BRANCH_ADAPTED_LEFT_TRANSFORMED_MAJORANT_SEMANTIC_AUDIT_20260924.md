# R4 left transformed-majorant semantic audit

Date: 2026-09-24

`R4BranchAdaptedLeftTransformedMajorantAtom20260924.lean` has exactly two
public producers.

* `left_majorant_scaled_eq_transformed` uses `leftPowerScale_pow` with
  `L > 0` and `m > 0`; it proves only the literal pointwise exponent
  cancellation for `s = L^(n/m)`.
* `integrableOn_leftTransformedMajorant_Ioi` assumes `m > 0` and proves
  `IntegrableOn` of `exp(-u^(2m)/(2*2^(2n)))` on the positive ray.  It does
  not assert unrestricted Lebesgue integrability.

No theorem in this module applies the previous `Iic` change-of-variables
identity to the original R4 kernel or its majorant.  Consequently it proves
neither a restricted-integral comparison nor any component of the assembled
moment/normalizer display (13).
