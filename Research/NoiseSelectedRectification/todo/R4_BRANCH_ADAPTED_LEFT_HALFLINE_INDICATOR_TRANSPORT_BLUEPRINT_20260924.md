# R4 left-halfline indicator transport blueprint

Date: 2026-09-24

Let `s = L^(n/m)`, with `L > 0` and `m > 0`.  The prior atoms give, for
`u ≤ s*(L/2)`, the literal chain

```text
h(m,n,L; s⁻¹u)
≤ exp(-((s⁻¹u)^(2m) (L/2)^(2n))/2)
= exp(-u^(2m)/(2*2^(2n))).
```

Multiplication by the exact `Iic (s*(L/2))` indicator yields the pointwise
domination used by `integral_mono_ae`.  The profile's positive-ray
integrability is reflected through `u ↦ -u`; evenness gives the negative-ray
profile, and continuity supplies the compact interval from `0` to
`s*(L/2)`.  Therefore the atom proves

```text
∫_{y≤L/2} h(m,n,L;y) dy
≤ s⁻¹ ∫_{u≤s(L/2)} exp(-u^(2m)/(2*2^(2n))) du.
```

It does not estimate the remaining fixed-profile integral, combine the right
halfline, form a lower normalizer bound, or assemble display (13).
