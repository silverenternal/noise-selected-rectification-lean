# G4 law-level OU action atom blueprint (2026-09-12)

## Target

Record the independently checkable local analytic input for G4: the concrete
product Gaussian coupling has finite `L²` displacement and conditional velocity,
with a refresh-uniform action cap for `0 ≤ c ≤ 1`.

## Intended declarations

`LawBasedOUEnergy.displacement_memLp_two`,
`LawBasedOUEnergy.conditionalVelocity_memLp_two`,
`LawBasedOUEnergy.conditionalVelocity_action_le_displacement`, and
`LawBasedOUEnergy.conditionalVelocity_action_le_uniform_budget`.

These are fixed law-level statements on the explicit sample space. They are
supporting atoms for a future endpoint argument and do not define a closed
zero-refresh quotient/operator, a pointwise ODE field, an RLF, or a global flow.

## Gate

Accept only a successful focused Lean check and an axiom audit showing the
trusted boundary (`propext`, `Classical.choice`, `Quot.sound`) with no
`sorryAx`.
