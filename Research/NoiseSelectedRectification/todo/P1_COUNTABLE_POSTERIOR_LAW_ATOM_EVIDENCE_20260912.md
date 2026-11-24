# P1 countable posterior-law atom (2026-09-12)

## Checked artifact

From the repository root, the command

```text
lake env lean Research/NoiseSelectedRectification/P1CountablePosteriorLaw.lean \
  -o /tmp/P1CountablePosteriorLaw.nonce.olean
```

exits `0`.  The checked declarations are the countable dominated-convergence
and Tannery atoms
`branchLawL1_tendsto_zero_of_dominated`,
`branchTotalVariation_tendsto_zero_of_dominated`,
`posteriorWeight_domination_of_tannery`,
`posteriorWeight_totalVariation_tendsto_zero_of_tannery`, and
`boundedObservableDifference_tendsto_zero_of_dominated`.

`#print axioms` reports only `propext`, `Classical.choice`, and `Quot.sound`;
there is no `sorryAx` or user axiom.

## Scope boundary

This is a conditional countable branch-series assembly lemma.  Its hypotheses
already provide domination and branch limits.  It does not establish the
NSR-S physical-cell `G_q` majorant, fixed-slice nonlinear area/coarea formula,
or the evidence floor/minimum-codimension comparison.  G2-3 therefore remains
`in_progress`.
