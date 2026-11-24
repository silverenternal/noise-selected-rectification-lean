# N1 affine uniform normal constant evidence (2026-09-24)

## Artifacts

- Blueprint:
  `todo/N1_AFFINE_UNIFORM_NORMAL_CONSTANT_BLUEPRINT_20260924.md`
- Lean source:
  `N1AffineUniformNormalConstant20260924.lean`
- Semantic audit:
  `todo/N1_AFFINE_UNIFORM_NORMAL_CONSTANT_SEMANTIC_AUDIT_20260924.md`

## Implemented theorem chain

1. `affineUniformNormalDeterminantConstant_lt_top`
2. `lintegral_determinant_mul_affineNormalEnvelope_le_uniformConstant`
3. `lintegral_fibrewiseDisjointified_affineCoupledDensity_le_uniformConstant`
4. `lintegral_fibrewiseDisjointified_le_uniformConstant_mul_sameCrossImage`
5. `lintegral_fibrewiseDisjointified_le_uniformConstant_mul_affineCrossImage`
6. `physicalMass_le_uniformConstant_mul_sameCrossImage_of_explicitCOV`

## Static evidence

- The normal window definition contains no index.
- The determinant envelope is definitionally `1`.
- The common bound is definitionally `ENNReal.ofReal (2 * R)`.
- The same-cross-image conclusions contain no `sliceCharge` and no
  `canonicalPhysicalRegion`.
- Tangent ownership uses the already checked `disjointifyCover` construction.

## Replay status

The focused serial replay passed:

```text
lake env lean Research/NoiseSelectedRectification/N1AffineUniformNormalConstant20260924.lean
```

All printed declarations depend only on `propext`, `Classical.choice`, and
`Quot.sound`; no `sorryAx` remains. Current status: `passed_scoped`.
