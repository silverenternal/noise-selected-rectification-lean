# R4 right weighted-halfline integral transport blueprint

Date: 2026-09-24

Let `s = L^(m/n) = rightPowerScale L m n`.  For `L>0`, `n>0`, and
`α≥0`, the atom proves

```text
∫_{y∈Ici(L/2)} d_L(y)^α h(m,n,L;y) dy
≤ s⁻¹ (s⁻¹)^α
    ∫_{u∈Ici(s(L/2-L))} |u|^α exp(-u^(2n)/(2*2^(2m))) du.
```

The coordinate is literally `u=s(y-L)`: translation by the right contact
comes before positive dilation.  Thus the image endpoint is exactly
`s*(L/2-L)`, `s⁻¹` is the Lebesgue Jacobian, and `(s⁻¹)^α` is the weight
factor.  The active order is `n`; `m` remains only in the frozen left-contact
constant.

This is one right-branch restricted-integral inequality.  It does not join
the left branch, evaluate the profile mass, form a global moment, compare a
normalizer, or establish display (13) or (14).
