# N1 affine integrable separable envelope evidence (2026-09-24)

## Artifacts

- Blueprint:
  `todo/N1_AFFINE_INTEGRABLE_SEPARABLE_ENVELOPE_BLUEPRINT_20260924.md`
- Lean source:
  `N1AffineIntegrableSeparableEnvelope20260924.lean`
- Semantic audit:
  `todo/N1_AFFINE_INTEGRABLE_SEPARABLE_ENVELOPE_SEMANTIC_AUDIT_20260924.md`

## Implemented theorem chain

1. `affineSeparableGaussianRate_pos`
2. `quarter_normal_add_tangent_sq_le_coupled_quadratic`
3. `affineCoupledDensity_le_integrable_separableEnvelope`
4. `lintegral_affineSeparableNormalEnvelope_lt_top`
5. `lintegral_affineSeparableTangentEnvelope_lt_top`
6. `lintegral_affineCoupledDensity_productCylinder_le_separableProduct`
7. `lintegral_affineCoupledDensity_productCylinder_lt_top`
8. `lintegral_affineCoupledDensity_fullPlane_lt_top`
9. `lintegral_fibrewiseDisjointified_affineCoupledDensity_lt_top`
10. `lintegral_affineExplicitFibrewisePhysicalWeight_lt_top`

## Static checks

- Both envelope exponents contain a strictly positive quadratic coefficient.
- The full-axis normal and tangent bounds are separate named theorems.
- The full-plane and exact physical-cell consumers are present.
- No `sorry` or `admit` occurs in the source.
- `git diff --check` passes for the new artifacts.

## Replay status

Required serial command:

```text
lake env lean Research/NoiseSelectedRectification/N1AffineIntegrableSeparableEnvelope20260924.lean
```

The focused serial replay passed. All printed declarations depend only on
`propext`, `Classical.choice`, and `Quot.sound`. Current status:
`passed_scoped`.
