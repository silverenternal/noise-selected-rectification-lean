# R7 moving-head full deficit decay evidence (2026-09-18)

## Artifact

`R7MovingHeadFullDeficitDecay20260918.lean`

## Kernel-checked result

`tendsto_movingHeadDeficit_zero` proves the literal split criterion for any
sequences `L n`, `T n` satisfying:

* `0 ≤ T n` and `T n → +∞`;
* the exact scalar critical-root equation at each pair;
* the second-half integral on `Ioc (T n / 2) (T n)` tends to zero.

The first-half integral tends to zero by the proved estimate
`((1+T) exp(-T/2) / 2) * criticalUniformHeadMass`; exponential domination is
checked in Lean.  Its nonnegativity is obtained from the actual pointwise
critical-root deficit comparison.  The final assembly uses the exact
`movingHeadDeficit_eq_halves` identity.

The corollary `tendsto_movingHeadDeficit_nat_root_zero` specializes `L n = n`
and discharges the second-half hypothesis using
`tendsto_criticalWeightedDeficit_secondHalf_nat_atTop_zero`.

## Validation

```text
lake env lean Research/NoiseSelectedRectification/R7MovingHeadFullDeficitDecay20260918.lean
```

passes with no `sorryAx` in the new theorem (only Lean foundational axioms
`propext`, `Classical.choice`, and `Quot.sound`). Full build and trusted
boundary counts must be refreshed after registration.

## Scope/disposition

This closes the scalar literal moving-head deficit for the stated root and
cutoff hypotheses. It does not identify the physical normalizer, establish a
phase/normalizer bridge, or close G3/G4; R7 remains `priority_unverified`.
