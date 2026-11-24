# R7 critical soft-cutoff outer limits — stages 03→05 evidence

The focused source proves:

- `tendsto_criticalEscapeDsoft_one_of_tendsto_atBot`;
- `tendsto_criticalEscapeDsoft_zero_of_tendsto_atTop`.

Validation:

```text
lake env lean \
  Research/NoiseSelectedRectification/R7CriticalDsoftPhaseLimits20260924.lean
```

passed.  Both printed theorem dependencies are exactly `propext`,
`Classical.choice`, and `Quot.sound`.

The stage-05 output is a reusable outer-map kernel.  A separate scoped module
must still prove divergence of the literal critical phase before these limits
say anything about `criticalSourceQL` or the physical posterior.
