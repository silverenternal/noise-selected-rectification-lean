# G2-2 affine C1-aligned integrability middleware evidence (2026-09-24)

## Artifact

`Research/NoiseSelectedRectification/G2_2AffineC1AlignedIntegrabilityMiddleware20260924.lean`

## Focused replay

```sh
lake env lean Research/NoiseSelectedRectification/G2_2AffineC1AlignedIntegrabilityMiddleware20260924.lean
```

Status: passed on 2026-09-24 in the coordinated serial shared-worktree replay.

## Audited declarations

- `AffineC1AlignedFirstNormalTubeCell.integrableOn_physicalGaussianLikelihood`;
- `AffineC1AlignedFirstNormalTubeCell.measurableSet_coordinatePreimage`;
- `AffineC1AlignedFirstNormalTubeCell.integrableOn_coordinateGaussianCOV_of_compactContainment`.

The printed axiom set for every declaration above is exactly:

```text
propext
Classical.choice
Quot.sound
```

The artifact contains no `sorry`, `admit`, `sorryAx`, or axiom declaration.

## Verified content

- the exact open physical square lies inside an explicit compact ambient hull;
- the literal physical Gaussian likelihood is integrable on `Q.P.cell`;
- the exact derivative-coordinate preimage is open and measurable;
- coordinate Gaussian-COV integrability follows from a compact sandwich
  inside the same retained inverse-C1 ball.
