# N1 explicit fibrewise local mass evidence (2026-09-24)

## Artifacts

- Blueprint:
  `todo/N1_AFFINE_EXPLICIT_FIBREWISE_LOCAL_MASS_BLUEPRINT_20260924.md`
- Lean source:
  `N1AffineExplicitFibrewiseLocalMass20260924.lean`
- Semantic audit:
  `todo/N1_AFFINE_EXPLICIT_FIBREWISE_LOCAL_MASS_SEMANTIC_AUDIT_20260924.md`

## Implemented theorem chain

1. `measurePreserving_affineExplicitProductChartInv`
2. `affineExplicitFibrewisePhysicalWeight_eq_translatedRaw`
3. `affineExplicitFibrewisePhysical_indicator_comp_inv`
4. `lintegral_affineExplicitFibrewisePhysicalWeight_eq_coordinate`
5. `lintegral_affineExplicitFibrewisePhysicalWeight_eq_frozenSeed`
6. `lintegral_affineExplicitFibrewisePhysicalCell_le_uniformConstant_mul_sameCrossImage`
7. `lintegral_affineExplicitFibrewisePhysicalCell_le_uniformConstant_mul_affineCrossImage`

## Static checks

- One physical weight is fixed by `q` and reused for every `n`.
- One normal constant, depending only on `R`, is reused for every `n`.
- Physical and coordinate cells use the same `q`, window, base and index.
- The final theorem retains the literal same-index cross-image.
- The source contains no `sorry` or `admit`.
- `git diff --check` passes for the new artifacts.

## Replay status

Required serial integration command:

```text
lake env lean Research/NoiseSelectedRectification/N1AffineExplicitFibrewiseLocalMass20260924.lean
```

The focused serial replay passed. All printed declarations depend only on
`propext`, `Classical.choice`, and `Quot.sound`. Current status:
`passed_scoped`.
