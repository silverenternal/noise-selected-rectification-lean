# N2 Gaussian cell integral budget bridge

## Target

For the literal promoted allocation cell `C_{ε,n}`, prove a uniform estimate

```text
∫_{C_{ε,n}} c_d exp(-‖x‖²/2) residualGaussianLikelihood(data, ε, x) dx
  ≤ K ε^q M_n,
```

where `M_n = closedGridIntrinsicGqStratumMass q data ... n`, and `K` does not
depend on admissible `ε` or `n`.  A rescaled normal-coordinate formulation
with the same quantifiers is equivalent for N2's budget consumer.

## Required inputs

1. A measurable normal-tube/chart decomposition of each physical cell.
2. The fixed-slice area identity and a normal Jacobian estimate, uniform over
   the cell and the noise window.
3. A comparison from the resulting weighted physical integral to `M_n`.
4. Summability of `M_n` over strata, so `P2UniformCellIntegralBudget` can
   select one finite head independent of `ε`.

The pointwise bound `residualGaussianLikelihood ≤ 1` proves only Gaussian
weight domination and does not imply item 3.  Until item 3 is proved from the
NSR-S hypotheses, the bridge must remain open; adding `mass_le_budget` as an
assumption would merely restate the obligation.

## Local search result (2026-09-13)

The repository contains only witness-specific reductions:
`P2NSRSPeriodicBudgetReduction.periodic_isolated_stratumMass_eq_liveValue`
identifies a zero-dimensional periodic stratum with its live integrand, and
`periodicSheet_closedGridIntrinsicGq_le_gaussianEnvelope` bounds the periodic
sheet integrand pointwise. Neither theorem mentions
`promotedPhysicalTubeAllocation` or its residual likelihood, so they cannot
discharge item 3 for the general NSR-S interface.
