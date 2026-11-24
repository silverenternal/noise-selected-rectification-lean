# G2-2 retained allocation area closure semantic audit (2026-09-24)

`AffineCommonWindowRetainedAllocation.exists_labelZero_areaCertificate` uses
the package's own `A`, `firstCell`, `commonInverseWindow 0`, and
`commonInverseNeighborhood 0`.  Its area window is constructed at the same
literal centre by `exists_affineAnchoredCertifiedAreaWindow`.  The selected
square and all later map/area fields are produced by the registered
label-zero localization chain.

No allocation, inverse window, open-cell premise, radius, tangent-cell
containment, or area identity is supplied by the caller.  The exact remaining
input is

```text
affineCanonicalChild ... k ∈ 𝓝[zeroFibre] center₀.
```

The checked first-child countermodel shows why this input cannot be replaced
by centre membership or union coverage.  The theorem makes no nonescape,
posterior, general-G2, novelty, or priority claim.
