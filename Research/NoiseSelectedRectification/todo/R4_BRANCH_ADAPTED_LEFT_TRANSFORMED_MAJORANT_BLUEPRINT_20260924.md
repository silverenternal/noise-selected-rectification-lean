# R4 left transformed-majorant blueprint

Date: 2026-09-24

For `L > 0` and `m > 0`, retain the already-registered scale
`s = L^(n/m)`.  The earliest post-transport statement is the pointwise
identity

```text
exp(-((s⁻¹ u)^(2m) (L/2)^(2n))/2)
  = exp(-u^(2m)/(2 * 2^(2n))).
```

The fixed right-hand profile is then proved integrable on `Ioi 0`, using the
Mathlib `rpow` exponential-integrability theorem after converting the natural
even power.  This file intentionally does not turn the prior `Iic` transport
identity and pointwise majorant into a restricted integral inequality.  It
does not give a negative-ray or whole-line profile statement, a kernel
integral bound, a root lower mass, or display (13).
