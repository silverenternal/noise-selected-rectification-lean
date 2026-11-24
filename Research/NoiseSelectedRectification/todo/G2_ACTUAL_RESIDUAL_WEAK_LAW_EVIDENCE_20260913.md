# Actual residual posterior weak-law evidence

Blueprint: `todo/G2_ACTUAL_RESIDUAL_WEAK_LAW_BLUEPRINT_20260913.md`.
Implementation: `P2ActualResidualProbabilityLaw.lean`.
Log: `todo/G2_ACTUAL_RESIDUAL_WEAK_LAW_CHECK_20260913.log`.

## Implemented result

`residualProbabilityMeasure` constructs a probability-valued family from a
clean NSR-S skeleton and a probability prior. On `epsilon > 0`, it uses the
literal full `residualPosteriorMeasure` and its existing proved probability
certificate. On nonpositive noise, it returns the prior.
`coe_residualProbabilityMeasure_of_pos` proves exact equality with the actual
posterior measure throughout the research domain.

`periodicResidualProbabilityLaw_tendsto` proves weak topological convergence
of the actual periodic residual law to `periodicResidualLimitLaw`. This
theorem has no added `hprob`, observable reassembly, or `hBL` premise: the
normalized Gaussian prior, clean-stratum certificate, full posterior BL limit,
and limit-law probability certificate are all instantiated from existing
project theorems. Nonpositive-noise extension does not affect the
`nhdsWithin 0 (Ioi 0)` limit.

## Verification and scope

From repository root:

```text
lake env lean Research/NoiseSelectedRectification/P2ActualResidualProbabilityLaw.lean
```

Exit code 0, no warnings. Both printed theorem axioms are exactly `propext`,
`Classical.choice`, and `Quot.sound`. No `sorryAx` or user axiom occurs.

This closes the probability-valued weak-topology interface for the actual
periodic witness, rather than assuming its probability or limiting law.
General NSR-S geometric estimates and global posterior limits remain open;
the witness theorem alone does not pass G2-3.
