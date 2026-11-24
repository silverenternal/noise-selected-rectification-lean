# R4 weighted-kernel negative-reflection blueprint

Date: 2026-09-24

For the literal weighted integrand

```text
twoContactDistance L y ^ alpha * h m n L y,
```

record two exact coordinate transports.  Scalar negation sends `(L,y)` to
`(-L,-y)` and leaves both the two-contact distance and kernel unchanged.
Separately, the translation `y ↦ y - L` identifies the original integrand
with the one having parameters `(n,m,-L)`.  Both coordinate maps preserve
Lebesgue measure, so each pointwise identity gives a full-line integral
identity.

No bound, integrability assertion, quotient manipulation, positive/compact
separation reduction, uniform constant, normalized law, or display (13)
claim is included here.
