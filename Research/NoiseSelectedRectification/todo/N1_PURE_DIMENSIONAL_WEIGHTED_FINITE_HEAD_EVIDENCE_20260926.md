# N1 pure-dimensional bounded weighted finite-head tail (2026-09-26)

Lean module: `N1PureDimensionalWeightedFiniteHead20260926.lean`

The theorem `exists_finset_uniform_bounded_weighted_certifiedFiniteNoiseMass_tail_lt` takes the existing pure-dimensional closed-grid budget, ownership, nonempty-fibre, and stratum-dimension hypotheses, together with a nonnegative index weight bounded by a finite `C`. Given any `η > 0` with `C * η < δ`, it returns one allocation and one finite head that work for every positive noise parameter, and bounds the weighted omitted certified finite-noise mass by `δ`.

The proof reuses the registered uniform unweighted finite-head theorem and the pointwise inequality `weight i * mass i ≤ C * mass i`, followed by `ENNReal.tsum_mul_left`. It is an ENNReal countable-envelope result only: it does not assert physical image transport, coarea/Hausdorff identification, cell limits, or a posterior theorem.

Validation:

```text
lake env lean Research/NoiseSelectedRectification/N1PureDimensionalWeightedFiniteHead20260926.lean
```

passes; the declaration's printed axioms are `propext`, `Classical.choice`, and `Quot.sound` (no `sorryAx`). The module is registered in `lakefile.lean`.
