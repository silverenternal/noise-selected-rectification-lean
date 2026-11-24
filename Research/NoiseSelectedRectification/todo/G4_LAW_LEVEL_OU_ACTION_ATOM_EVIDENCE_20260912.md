# G4 law-level OU action atom evidence (2026-09-12)

## Verification

From repository root `/home/hugo/codes/noise-selected-rectification-lean`:

```text
lake env lean Research/NoiseSelectedRectification/LawBasedOUEnergy.lean
```

Exit code: **0** (2026-09-12). The file's explicit `#print axioms` output
for all declarations reports only `propext`, `Classical.choice`, and
`Quot.sound`; no `sorryAx` occurs.

## Certified content

The check certifies finite `L²` membership of source/refresh/target and their
displacement, conditional expectation factorization at each fixed `(κ,c,t)`,
finite conditional-velocity `L²` action, contraction of action under
conditional expectation, and the uniform bound
`3*‖sourceX‖₂ + ‖sourceW‖₂` for `0 ≤ c ≤ 1`.

## Scope boundary

This is a law-level finite-action atom on the explicit independent Gaussian
coupling. It supplies no joint `(t,z)` regularity, zero-refresh quotient
closure, deterministic vector field, RLF, endpoint convergence, or nonlinear
Brenier uniqueness. Therefore it does not close G4-1; it is supporting
evidence only.
