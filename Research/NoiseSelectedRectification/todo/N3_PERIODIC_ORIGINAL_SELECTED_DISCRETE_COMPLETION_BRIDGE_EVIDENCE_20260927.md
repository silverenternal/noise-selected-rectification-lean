# N3 periodic original selected discrete completion bridge (2026-09-27)

## Formal artifact

`N3PeriodicOriginalSelectedDiscreteCompletionBridge20260927.lean`

The theorem
`originalSelectedDiscreteCompletionDefect_tendsto_zero` defines the scalar
completion defect as the sum of:

1. the `ℓ¹` discrepancy between the literal original selected isolated
   root-label posterior weights and the explicit normalized isolated
   second-order coefficient law; and
2. the exact off-tube remainder mass recorded by the cemetery label.

Under the displayed canonical `HasCanonicalNearLevelNonescape` premise and
nonempty zero fibre, the defect tends to zero as positive noise tends to zero.
The proof is the sum of the already proved root-label `ℓ¹` convergence and
cemetery-mass convergence, using `Tendsto.add`.

## Scope boundary

This is a discrete observable/cell-limit bridge. It does not assert ambient
physical total-variation convergence, does not identify canonical cells with a
replacement atlas, and does not remove the canonical nonescape premise. It is
therefore safe middleware for a later finite-head/numerator assembly.

## Verification

- `lake env lean Research/NoiseSelectedRectification/N3PeriodicOriginalSelectedDiscreteCompletionBridge20260927.lean`
- Trusted axioms printed: `propext`, `Classical.choice`, `Quot.sound` only.
