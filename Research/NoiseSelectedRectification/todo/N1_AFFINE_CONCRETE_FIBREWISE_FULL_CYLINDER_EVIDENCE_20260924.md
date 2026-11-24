# N1 affine concrete fibrewise full-cylinder evidence (2026-09-24)

## Authoritative source

`Research/NoiseSelectedRectification/N1AffineConcreteFibrewiseFullCylinder20260924.lean`

## Main exports

- `measurableSet_affineEncodedJointImageTangentBase`
- `pairwiseDisjoint_affineEncodedJointImageTangentBase`
- `iUnion_affineEncodedJointImageTangentBase_eq_univ`
- `disjointifyCover_affineEncodedJointImageTangentBase_eq`
- `volume_disjointify_affineEncodedJointImageTangentBase_eq_H1`
- `measurableSet_affineConcreteFibrewisePhysicalCell`
- `pairwiseDisjoint_affineConcreteFibrewisePhysicalCell`
- `iUnion_affineConcreteFibrewisePhysicalCell_eq_fullCylinder`
- `lintegral_affineConcreteFibrewisePhysicalCell_le_uniformConstant_mul_sameCrossImage`
- `affineCoupledDensity_le_tangentGaussianEnvelope`
- `lintegral_affineTangentGaussianEnvelope_lt_top`
- `lintegral_affineCoupledDensity_fullCylinder_lt_top`
- `lintegral_affineExplicitFibrewisePhysicalWeight_fullCylinder_eq_coordinate`
- `lintegral_iUnion_affineConcreteFibrewisePhysicalCell_lt_top`

## Focused replay

The unregistered direct dependencies were first compiled locally with
`lake env lean -o`; no registry file was changed.  Then the focused command
passed:

```text
lake env lean \
  Research/NoiseSelectedRectification/N1AffineConcreteFibrewiseFullCylinder20260924.lean
```

All printed theorem audits report only:

```text
propext
Classical.choice
Quot.sound
```

