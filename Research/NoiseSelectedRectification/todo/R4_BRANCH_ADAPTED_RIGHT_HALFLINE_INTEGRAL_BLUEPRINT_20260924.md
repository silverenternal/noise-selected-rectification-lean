# R4 branch-adapted right-halfline integral blueprint

Date: 2026-09-24

For positive contact orders and `L > 0`, retain the literal right midpoint
domain `Ici (L / 2)`.  The registered pointwise majorant is

```text
h m n L y ≤ exp (-((y - L)^(2n) * (L/2)^(2m)) / 2).
```

Thus the right displacement retains order `n`, the frozen left contact retains
order `m`, and the factor `/ 2` is literal.  Its restricted integral yields
the same oriented inequality.

The exact transport is deliberately split into two measure identities.  First
`y = t + L` maps `Ici (L/2)` to `Ici (L/2 - L)`.  Then, for
`s = L^(m/n) > 0`, `t = s⁻¹ u` maps that set to
`Ici (s * (L/2 - L))` and contributes the Jacobian `s⁻¹`.  The scale identity
is `s^(2n) = L^(2m)`.

No left/right sum, normalizer lower bound, relative moment estimate, or
display (13) is asserted.
