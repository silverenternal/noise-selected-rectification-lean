# G4 weighted-Hodge stationarity atom evidence (2026-09-12)

Focused check from the repository root:

```text
lake env lean Research/NoiseSelectedRectification/WeightedHodgeStationarity.lean \
  -o /tmp/WeightedHodgeStationarity.recheck.olean
```

Exit code: `0`.  The checked declarations
`eq_zero_of_mem_and_orthogonal`, `norm_le_of_mem_and_approx_orthogonal`,
`StationarityCertificate.eq_zero`, and
`derivative_annihilates_locally_constant_constraint` use only
`propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` occurs.

The result is a abstract real inner-product orthogonality/stationarity atom.  It does
not establish a closed OU quotient, dissipation, global weak stationarity,
RLF, or nonlinear Brenier uniqueness.  G4-1 therefore remains `blocked`.
