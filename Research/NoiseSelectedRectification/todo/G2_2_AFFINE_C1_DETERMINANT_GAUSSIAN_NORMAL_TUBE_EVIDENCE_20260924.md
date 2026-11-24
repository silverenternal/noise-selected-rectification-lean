# G2-2 affine C1 determinant Gaussian normal-tube evidence (2026-09-24)

## State

`passed_scoped`.

## Artifact

`Research/NoiseSelectedRectification/G2_2AffineC1DeterminantGaussianNormalTube20260924.lean`

Main declarations:

```lean
AffineC1AlignedFirstNormalTubeCell
  .lintegral_gaussianPhysical_le_determinantConstant_mul_sliceCharge

AffineC1AlignedFirstNormalTubeCell
  .determinantNormalConstant_ne_top
```

The first closes the C1 inverse window, direct cylinder, envelope
measurability, projected-window normal integral, and retained base-weight
bound on one unchanged `Q.P`.  The second proves finiteness of the displayed
normal constant from `H ≠ ⊤`.

## Focused replay

Command:

```sh
lake env lean \
  Research/NoiseSelectedRectification/G2_2AffineC1DeterminantGaussianNormalTube20260924.lean
```

Result: exit code `0`.

Both declarations report only:

```text
propext
Classical.choice
Quot.sound
```

There is no `sorryAx`.

## Remaining edge

Supply a finite `H` for the exact selected-local-inverse determinant on the
literal product domain.  The module deliberately leaves physical/coordinate
integrability, coordinate-cell measurability, and live product-density
measurability explicit.

The module is not registered here, and no global ledger was edited.
