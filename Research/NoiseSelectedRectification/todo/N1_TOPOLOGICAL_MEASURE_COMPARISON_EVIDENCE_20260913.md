# N1 topological local comparison and limiting equality

`P2TopologicalMeasureComparison.lean` proves two new integration steps:

- `measure_le_mul_of_local_comparison`: local inequalities on neighbourhoods
  of every point of one fixed measurable set yield the global inequality.
  A countable cover is derived using second countability; no supplied
  countable atlas or finite-mass hypothesis is needed.
- `measure_eq_of_local_comparison_tendsto_one`: two such comparisons with
  coefficients tending to one imply equality on the fixed domain. ENNReal
  infinite values are handled using multiplication continuity at factor one.

The blueprint is `N1_TOPOLOGICAL_MEASURE_COMPARISON_BLUEPRINT_20260913.md`.
From the Lake root:

```text
lake env lean Research/NoiseSelectedRectification/P2TopologicalMeasureComparison.lean
lake build Research.NoiseSelectedRectification.P2TopologicalMeasureComparison Research.NoiseSelectedRectification.P2ContinuousJacobianComparison Research.NoiseSelectedRectification.P2UniformCellIntegralBudget
```

The focused check (session 24910) and subsequent target build (session 12880,
2966 jobs) both reached exit 0. Both theorems' printed axioms are exactly
`propext`, `Classical.choice`, `Quot.sound`. Build log:
`/tmp/nsr-local-area-budget-build-20260913.log`.
Source SHA-256:
`7510c15356a95df0f1b1d274627aff834f17f4cd357941192f05e2c3e2aded0a`.

The theorem concerns arbitrary measures with proved local comparisons. The
actual image measure and Jacobian-weighted measure must still be instantiated
and those local comparisons supplied by geometric proofs before a nonlinear
area identity is counted as proved.
