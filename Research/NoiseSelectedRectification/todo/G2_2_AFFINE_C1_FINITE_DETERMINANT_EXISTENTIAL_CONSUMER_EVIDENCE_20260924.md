# G2-2 affine C1 finite-determinant existential consumer evidence (2026-09-24)

## State

`passed_scoped`.

## Artifact

`Research/NoiseSelectedRectification/G2_2AffineC1FiniteDeterminantExistentialConsumer20260924.lean`

Main declaration:

```lean
AffineC1AlignedFirstNormalTubeCell
  .exists_refinement_gaussianPhysical_le_finiteNormalConstant_mul_sliceCharge
```

The module also defines the dependent four-field interface
`AffineC1DeterminantAnalyticInputs Q' prior epsilon`.

## Focused replay

Command:

```sh
lake env lean \
  Research/NoiseSelectedRectification/G2_2AffineC1FiniteDeterminantExistentialConsumer20260924.lean
```

Result: exit code `0`.

The main theorem reports only:

```text
propext
Classical.choice
Quot.sound
```

There is no `sorryAx`.

## Exact advancement

The previously explicit finite determinant premise is now supplied by an
existential half-radius refinement of any C1-aligned cell.  The same witness
is passed to the direct determinant Gaussian normal-tube consumer, producing
a finite normal constant and the slice-charge bound conditionally on analytic
inputs stated for that refined witness.

The module is not registered here, and no global ledger was edited.
