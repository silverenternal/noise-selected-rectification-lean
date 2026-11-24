# R7 critical-root exponentiated counterterm evidence (2026-09-19)

## Status

`proved` as a fixed-scalar Lean atom; R7's general NSR-S phase bridge remains
`priority_unverified`.

## Registered theorem

Module `Research.NoiseSelectedRectification.R7CriticalRootExpCounterterm20260919`
registers
`VPSP.R7CriticalRootExpCounterterm20260919.tendsto_critical_root_ratio_sub_exp_counterterm`.
For every nonnegative selected root family `T` satisfying the literal critical
scalar equation at natural cutoff `n`, it proves

```text
T n / (2*n) - exp (log (2*n) / (2*n)) -> 0.
```

The proof combines the registered logarithmic ratio and second-order atoms,
exponentiates the counterterm using continuity of `exp`, and uses eventual
positivity of `T n/(2*n)` only for the already established root ratio limit
(the theorem itself then follows by subtraction of two limits).

## Kernel/build checks

```sh
lake env lean Research/NoiseSelectedRectification/R7CriticalRootExpCounterterm20260919.lean
lake build Research.NoiseSelectedRectification.R7CriticalRootExpCounterterm20260919
lake env lean scripts/NSRTrustedBoundary.lean
```

The focused file has no untrusted axioms (`propext`, `Classical.choice`, and
`Quot.sound` only). The theorem is an explicit scalar asymptotic and does not
construct an NSR-S normalizer, posterior, or moving-phase limit.
