# R7 quantitative escaped sign-ratio perturbation bound (2026-09-19)

`R7EscapeSignRatioPerturbationBound20260919.lean` proves the finite
two-branch estimate: if `A,B>0`, `|ePlus| ≤ EPlus`, `|eMinus| ≤ EMinus`, the
budgets are nonnegative, and `0 < L ≤ A+B+ePlus+eMinus`, then

```text
| positiveSignMass (A+ePlus) (B+eMinus)
    - positiveSignMass A B |
  ≤ (B*EPlus + A*EMinus) / ((A+B)*L).
```

It combines the exact cross-error identity with monotonicity of positive
division.  The theorem is kernel checked with no `sorryAx` (only
`propext`, `Classical.choice`, and `Quot.sound` are reported).  It is a
conditional finite-error interface and does not establish R7 cutoff
estimates or a general NSR-S theorem; R7 remains `priority_unverified`.

Validation on 2026-09-19:

```text
lake env lean Research/NoiseSelectedRectification/R7EscapeSignRatioPerturbationBound20260919.lean
```

passed.
