# Evidence: affine aligned coupled Gaussian consumer (2026-09-24)

## Artifact

`Research/NoiseSelectedRectification/G2_2AffineAlignedCoupledGaussianConsumer20260924.lean`

Main theorem:

`AffineAlignedFirstNormalTubeCell.lintegral_gaussianPhysical_le_projectedCoupledConstant_mul_sliceCharge`

The strengthened C1 theorem is:

`AffineC1AlignedFirstNormalTubeCell.lintegral_gaussianPhysical_le_projectedCoupledConstant_mul_sliceCharge`

It additionally discharges the caller-supplied inverse-window containment,
target, agreement, and C1 premises from the refined-cell package.

## Focused replay

```text
lake build Research.NoiseSelectedRectification.G2_2AffineAlignedCoupledGaussianConsumer20260924
Build completed successfully (8971 jobs).
```

The printed axiom report contains only:

```text
propext
Classical.choice
Quot.sound
```

No `sorryAx` occurs in the successful replay.

## Exact result

Under the physical inverse-COV analytic inputs and one literal live-density to
coupled-density pointwise comparison, the physical Gaussian mass on `P.cell`
is bounded by the finite projected coupled normal constant times the exact
canonical slice charge at index `0`.

## Remaining boundary

The theorem does not prove its live-density comparison premise and does not
remove the physical/coordinate integrability and measurability inputs.
