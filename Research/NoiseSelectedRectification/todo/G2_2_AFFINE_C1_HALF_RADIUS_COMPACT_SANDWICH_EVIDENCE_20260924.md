# G2-2 affine C1 half-radius compact sandwich evidence (2026-09-24)

## Artifact

`Research/NoiseSelectedRectification/G2_2AffineC1HalfRadiusCompactSandwich20260924.lean`

## Focused replay

```sh
lake env lean Research/NoiseSelectedRectification/G2_2AffineC1HalfRadiusCompactSandwich20260924.lean
```

Result: passed on 2026-09-24.

The printed axiom sets for

- `AffineC1AlignedFirstNormalTubeCell.exists_halfRadius_compactSandwich`;
- `AffineC1AlignedFirstNormalTubeCell.exists_halfRadius_coordinateGaussianCOV_integrable`

are exactly:

```text
propext
Classical.choice
Quot.sound
```

## Verified content

- a same-allocation half-radius `Q'` is constructed without dependent subtype
  transport;
- an explicit compact `K` is returned with both literal sandwich inclusions;
- for every compatible Gaussian prior and `epsilon > 0`, the exact live
  Jacobian Gaussian-COV integrand is integrable on
  `e(Q') ⁻¹' (selectedChart(Q') '' Q'.P.cell)`.

No `sorry`, `admit`, `sorryAx`, or axiom declaration is present.

