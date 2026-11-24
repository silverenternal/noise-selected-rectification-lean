# N1 affine fixed-centre full-cylinder exhaustion evidence (2026-09-24)

## Status

`passed_scoped`; registered replay passed.

## Artifacts

- `N1AffineFixedCentreFullCylinderExhaustion20260924.lean`
- `todo/N1_AFFINE_FIXED_CENTRE_FULL_CYLINDER_EXHAUSTION_BLUEPRINT_20260924.md`
- `todo/N1_AFFINE_FIXED_CENTRE_FULL_CYLINDER_EXHAUSTION_SEMANTIC_AUDIT_20260924.md`

## Implemented chain

1. `measurableSet_affineFixedCentreFullCylinder`
2. `monotone_affineFixedCentreFullCylinder`
3. `aecover_affineFixedCentreFullCylinder`
4. `monotone_affineFixedCentreFullCylinderNat`
5. `iUnion_affineFixedCentreFullCylinderNat`
6. `tendsto_affineExplicitFibrewisePhysicalRawMeasure_cylinderNat`
7. `lintegral_affineExplicitFibrewisePhysicalWeight_fullPlane_eq_coordinate`
8. `lintegral_affineExplicitFibrewisePhysicalWeight_fullPlane_lt_top`
9. `tendsto_lintegral_affineFixedCentreFullCylinder`
10. `tendsto_lintegral_affineFixedCentreFullCylinder_compl_zero`

## Static checks

- The radius index is `R : ℝ` with filter `atTop`.
- The centre is fixed throughout each theorem.
- The domain, weight, and measure are the literal requested objects.
- Tail subtraction is used only after proving the total and every restricted
  integral are below infinity.
- No `sorry` or `admit` occurs in the source.
- Static whitespace checks pass.

## Serial and registered replay

```text
lake env lean Research/NoiseSelectedRectification/N1AffineFixedCentreFullCylinderExhaustion20260924.lean
```

The focused command exited successfully.  The module is registered in
`FlowAArchitectureProofs` and the transitive trusted-boundary import.  The
registered build completed 9,987 jobs; the trusted-boundary source scan
passed, and the transitive audit checked 16,239 VPSP declarations.  The four
printed declarations use only `propext`, `Classical.choice`, and `Quot.sound`.
