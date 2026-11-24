# R7 critical source `q_L` pointwise limit — stages 03→05 evidence

The focused source proves:

- `tendsto_criticalSourceQL_succ_one`;
- `tendsto_criticalSourceQL_succ_zero`;
- `tendsto_selectedCriticalRoots_criticalSourceQL_one`;
- `tendsto_selectedCriticalRoots_criticalSourceQL_zero`.

Validation:

```text
lake env lean \
  Research/NoiseSelectedRectification/R7CriticalSourceQLPointwiseLimit20260924.lean
```

passed.  Every printed theorem depends exactly on `propext`,
`Classical.choice`, and `Quot.sound`.

The stage-05 deliverable closes pointwise convergence of the literal scalar
source density for each fixed `r` in `(0,1)` and `(1,∞)`.  Endpoint removal,
lifting to the two-sign common reference, Scheffé assembly, and the final
posterior-to-uniform TV limit remain separate obligations.
