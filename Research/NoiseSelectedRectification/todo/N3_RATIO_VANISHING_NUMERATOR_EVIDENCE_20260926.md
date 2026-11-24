# N3 ratio vanishing numerator evidence (2026-09-26)

`N3RatioVanishingNumerator20260926.lean` proves the two analytic adapters:

- `VPSP.N3RatioVanishingNumerator20260926.tendsto_div_zero_of_tendsto_zero_of_tendsto_pos`: if `num → 0` and `den → D` with `0 < D`, then `num / den → 0`;
- `VPSP.N3RatioVanishingNumerator20260926.tendsto_const_mul_div_zero_of_tendsto_zero_of_tendsto_pos`: the same statement after multiplication of the numerator by a fixed scalar.

The proof is the kernel-checked `Tendsto.div` theorem with the explicit nonzero denominator limit. No allocation, physical image, coarea, tail, or posterior assembly claim is made; all such hypotheses remain caller obligations.

Focused verification:

```text
lake env lean Research/NoiseSelectedRectification/N3RatioVanishingNumerator20260926.lean
```

The module reports only `propext`, `Classical.choice`, and `Quot.sound`.
