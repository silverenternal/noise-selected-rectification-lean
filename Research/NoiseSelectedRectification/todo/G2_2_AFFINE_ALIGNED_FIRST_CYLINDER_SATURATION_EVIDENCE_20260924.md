# G2.2 affine aligned first-cell cylinder saturation evidence (2026-09-24)

## Lean artifact

`Research/NoiseSelectedRectification/G2_2AffineAlignedFirstCylinderSaturation20260924.lean`

Checked declarations:

- `AffineAlignedFirstNormalTubeCell.center_mem_cell`
- `AffineAlignedFirstNormalTubeCell.base_mem_alignedNormalWindow`
- `AffineAlignedFirstNormalTubeCell.hasAlignedCoordinateRectangularMixing`
- `AffineAlignedFirstNormalTubeCell.isCylindricalNormalDomain_of_mixing`
- `AffineAlignedFirstNormalTubeCell.cylindricalNormalDomain`
- `AffineAlignedFirstNormalTubeCell.mixing_of_isCylindricalNormalDomain`
- `AffineAlignedFirstNormalTubeCell.cylinder_iff_rectangularMixing`

## Focused replay

```text
lake env lean \
  Research/NoiseSelectedRectification/G2_2AffineAlignedFirstCylinderSaturation20260924.lean
exit 0
```

Printed axiom dependencies:

```text
propext
Classical.choice
Quot.sound
```

Source scan:

```text
rg -n "sorry|admit|axiom" \
  Research/NoiseSelectedRectification/G2_2AffineAlignedFirstCylinderSaturation20260924.lean
no matches
```

## Status

`passed` as a direct cylinder-saturation producer on the literal aligned
physical square, plus typed middleware and converse exact-obstruction evidence.

The separate measurability premise for `alignedNormalWindow` is not part of
`IsCylindricalNormalDomain` and remains an adjacent open atom.
