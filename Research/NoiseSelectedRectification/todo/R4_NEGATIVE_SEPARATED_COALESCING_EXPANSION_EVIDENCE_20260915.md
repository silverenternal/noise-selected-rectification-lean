# R4 negative separated coalescing expansion

Date: 2026-09-15

Status: **proved and integrated as a scoped symmetry extension; independent
post-integration audit remains required.** This does not establish priority,
originality, Q2 fit, or submission readiness.

The existing separated theorem treats `tau -> 0+`. The scalar model permits
real `tau`; the new `thm:separated-negative` covers
`tau -> 0-`, `|tau| / epsilon^(1/(m+n)) -> infinity` and proves

```text
E(epsilon,tau) = rho(0) C_m epsilon^(1/m) |tau|^(-n/m)
 + rho(tau) C_n epsilon^(1/n) |tau|^(-m/n) + o(the two widths).
```

Put `s=-tau>0` and `rho_tilde(z)=rho(-z)`. The exact substitution `x=-z`
gives `E_(epsilon,-s)^rho = E_(epsilon,s)^(rho_tilde)` because
`(-z)^(2m)(-z+s)^(2n)=z^(2m)(z-s)^(2n)`. Since
`rho_tilde(0)=rho(0)` and `rho_tilde(s)=rho(-s)=rho(tau)`, the existing
positive theorem gives the formula. The second coefficient must be
`rho(tau)`: for `rho(x)=2+x/(1+x^2)`, replacing it by `rho(|tau|)` is false.

This is a reflection consequence, not a general coalescence result or a
priority claim. An independent line-by-line mathematical and post-build audit
is required before release use.
