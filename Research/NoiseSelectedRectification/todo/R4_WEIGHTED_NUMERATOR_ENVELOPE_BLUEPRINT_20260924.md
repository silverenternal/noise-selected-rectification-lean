# R4 weighted numerator envelope blueprint

Date: 2026-09-24

For `L>0`, `m>0`, `n>0`, and `α≥0`, set
`f(y)=twoContactDistance L y ^ α * h m n L y`. The target is the explicit
numerator inequality

```text
∫ f ≤ sL⁻¹ (sL⁻¹)^α ∫_{Iic(sL(L/2))} leftProfile
    + sR⁻¹ (sR⁻¹)^α ∫_{Ici(sR(L/2-L))} rightProfile,
```

where `sL = leftPowerScale L m n` and `sR = rightPowerScale L m n`.

The proof sequence is fixed:

1. obtain `Integrable f volume` from the concrete weighted-kernel producer;
2. reassemble exactly as `∫_{Iic(L/2)} f + ∫_{Ioi(L/2)} f`;
3. use `0≤f` and `Ioi(L/2) ⊆ Ici(L/2)` to bound the strict right term;
4. apply the existing left `Iic` and right `Ici` weighted transport bounds;
5. add the two inequalities.

The strict and closed right halflines are never identified. This is a
numerator envelope only: it does not evaluate the profiles, invoke a lower
bound for `H`, divide by any normalizer, or claim display (13) or (14).
