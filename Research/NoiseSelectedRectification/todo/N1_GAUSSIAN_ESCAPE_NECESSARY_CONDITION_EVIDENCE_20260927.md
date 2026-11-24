# N1 Gaussian escape necessary-condition atom (2026-09-27)

## Checked result

`N1GaussianEscapeNecessaryCondition20260927.lean` proves three theorems:

1. `escape_ratio_lower_bound`: for every real `x≥2`,
   `x/2-1 ≤ exp(x²/2-x-1/2)/x`.
2. `escape_ratio_unbounded`: that ratio exceeds any prescribed real `M` at
   some `x≥2`.
3. `escape_ratio_eventually_large`: for every `M`, it exceeds `M` at **every**
   sufficiently large `x`.

All proofs use Mathlib's `Real.add_one_le_exp` and real algebra. The focused
command

```sh
lake env lean Research/NoiseSelectedRectification/N1GaussianEscapeNecessaryCondition20260927.lean
```

passed on 2026-09-27. Each printed axiom closure contains only `propext`,
`Classical.choice`, and `Quot.sound`.

## Mathematical scope

The companion blueprint gives a concrete smooth standard-Gaussian model and
the actual interval evidence lower bound. The Lean file certifies the
divergent ratio in the final step; it does **not** certify the whole integral
counterexample. The latter must remain labeled an analytic argument unless
its interval monotonicity, Gaussian integral bound, and scale limit are
separately formalized. This is a necessary-condition obstruction to a
zero-section-only shortcut, not a closure of the generic N1 coarea gate and
not a counterexample to the full theorem with nonescape.
