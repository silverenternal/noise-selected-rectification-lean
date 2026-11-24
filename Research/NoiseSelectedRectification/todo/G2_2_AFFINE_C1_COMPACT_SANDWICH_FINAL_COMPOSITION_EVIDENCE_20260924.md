# Affine C1 compact-sandwich final composition evidence (2026-09-24)

## Artifact

`Research/NoiseSelectedRectification/G2_2AffineC1CompactSandwichFinalComposition20260924.lean`

## Exported results

1. `AffineC1AlignedFirstNormalTubeCell.exists_finite_determinantBound_of_compactSandwich`
   derives a finite live determinant constant directly from any literal
   compact-sandwich certificate of the same cell.
2. `AffineC1AlignedFirstNormalTubeCell.exists_compactSandwich_refinement_gaussianPhysical_le_finiteNormalConstant_mul_sliceCharge`
   returns one half-radius refinement, finite determinant and normal constants,
   and the Gaussian physical-mass bound by that normal constant times the
   canonical slice charge, with every analytic premise discharged internally.

## Replay

Focused command:

```text
lake env lean Research/NoiseSelectedRectification/G2_2AffineC1CompactSandwichFinalComposition20260924.lean
```

Result: success.

## Axiom audit

Both exported theorems report exactly:

```text
[propext, Classical.choice, Quot.sound]
```

No `sorryAx` occurs.

## Source checks

The Lean module and its blueprint/audit/evidence contain no placeholder proof
commands.  `git diff --check` passes for the added artifacts.
