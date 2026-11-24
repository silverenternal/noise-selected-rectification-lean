# N2 multiplicity-weighted `G_q` budget evidence (2026-09-25)

`N2MultiplicityWeightedGqBudget20260925.lean` proves
`tsum_le_owner_budget_of_fiber_weight`. It removes global injectivity by
assigning each child a nonnegative weight and requiring the sum of weights on
every label fibre to be bounded by an explicit owner weight. The total labelled
slice mass is then bounded by

```text
∑' alpha, ownerWeight alpha * ownerMass alpha
```

This is the precise multiplicity correction for repeated stratum labels. It
does not instantiate the required fibre weights for the current promoted
allocation, so the generic physical `G_q` budget remains open.

The same module also proves the constant-incidence specialization
`tsum_le_constant_owner_budget_of_fiber_card`: if every owner fibre has
counting mass at most `C`, the total slice mass is bounded by `C` times the
owner budget. The fibre-card bound remains an explicit caller hypothesis.

Validation: `lake env lean Research/NoiseSelectedRectification/N2MultiplicityWeightedGqBudget20260925.lean`.

The declaration uses only `propext`, `Classical.choice`, and `Quot.sound`.
