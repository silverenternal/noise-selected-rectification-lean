# G3/G4 supporting-atom replay (2026-09-13)

## Scope and blueprint

The replay target is deliberately the strongest currently available law-level
atom: `VPSP.LawBasedOUEnergy.conditionalVelocity_action_le_uniform_budget`.
The intended interface is a fixed-parameter conditional velocity on the
explicit product Gaussian coupling.  A successful replay certifies finite
`L²` action and Doob--Dynkin factorisation; it does not attempt to infer a
joint `(t,z)` field or a weak PDE.

## Kernel check

From the Lake root:

```text
lake env lean Research/NoiseSelectedRectification/LawBasedOUEnergy.lean
```

Exit status: `0`.

The declaration chain is:

`displacement_memLp_two` → `conditionalVelocity_memLp_two` →
`conditionalVelocity_action_le_displacement` →
`conditionalVelocity_action_le_uniform_budget`.

The file's `#print axioms` output contains only `propext`, `Classical.choice`,
and `Quot.sound`; in particular it contains no `sorryAx` or project-specific
axiom.

## Gate interpretation

This replay upgrades the G4 supporting evidence but leaves the G4-1 gate
blocked.  The theorem quantifies fixed `κ,c,t`; it supplies neither joint
time-state measurability nor an integrable time envelope for a posterior
curve.  It therefore cannot establish a global OU law, a regular Lagrangian
flow, the zero-refresh limit, or the weak source/PDE identification required
by G3/G4.

The missing obligations are semantic interfaces (joint disintegration,
time-uniform transport, and endpoint compactness), not Lean build failures.
