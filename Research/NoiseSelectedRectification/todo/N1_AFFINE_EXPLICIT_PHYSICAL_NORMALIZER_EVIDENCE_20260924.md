# N1 affine explicit physical normalizer evidence (2026-09-24)

## Status

`passed_scoped` by focused replay.

## Artifacts

- Blueprint:
  `todo/N1_AFFINE_EXPLICIT_PHYSICAL_NORMALIZER_BLUEPRINT_20260924.md`
- Lean source:
  `N1AffineExplicitPhysicalNormalizer20260924.lean`
- Semantic audit:
  `todo/N1_AFFINE_EXPLICIT_PHYSICAL_NORMALIZER_SEMANTIC_AUDIT_20260924.md`

## Main exports

1. `affineExplicitPhysicalNormalizer_eq_coordinate`
2. `lintegral_affineCoupledDensity_fullPlane_pos`
3. `lintegral_affineCoupledDensity_fullPlane_eq_pi`
4. `affineExplicitPhysicalNormalizer_pos`
5. `affineExplicitPhysicalNormalizer_lt_top`
6. `affineExplicitPhysicalNormalizer_eq_pi`
7. `lintegral_affineExplicitNormalizedPhysicalDensity_eq_one`
8. `affineExplicitNormalizedPhysicalDensity_eq_div_pi`
9. `affineExplicitNormalizedPhysicalMeasure_univ`
10. `affineExplicitNormalizedPhysicalMeasure_isProbability`

## Focused replay

Passed:

```text
lake env lean \
  Research/NoiseSelectedRectification/N1AffineExplicitPhysicalNormalizer20260924.lean
```

Every printed theorem audit reports only:

```text
propext
Classical.choice
Quot.sound
```

No `sorry` or `admit` occurs in the source.

## Registered replay

The module is registered in `FlowAArchitectureProofs` and the transitive
trusted-boundary import.  The registered build completed 9,987 jobs; the
trusted-boundary source scan passed, and the transitive audit checked 16,239
VPSP declarations with only the three permitted Lean foundations.
