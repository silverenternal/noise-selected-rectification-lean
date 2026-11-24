# R4 left weighted-halfline integral transport blueprint

Date: 2026-09-24

Let `s = L^(n/m)`. For `L>0`, `m>0`, and `α≥0`, the atom proves

```text
∫_{y∈Iic(L/2)} d_L(y)^α h(m,n,L;y) dy
≤ s⁻¹ (s⁻¹)^α ∫_{u∈Iic(s(L/2))} |u|^α exp(-u^(2m)/(2*2^(2n))) du.
```

`s⁻¹` is the Lebesgue Jacobian and `(s⁻¹)^α` is the exact weight factor. The
profile is first made integrable under `volume.restrict (Iic a)` for `a≥0`
by reflecting the positive ray and adjoining the compact interval.

This is one left-branch restricted-integral inequality. It does not evaluate
the profile mass, add the right branch, form a global weighted moment, compare
to a normalizer, or establish display (13) or (14).
