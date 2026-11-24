# Affine aligned Gaussian normal-tube evidence (2026-09-24)

Artifact:
`Research/NoiseSelectedRectification/G2_2AffineAlignedGaussianNormalTube20260924.lean`.

Main declaration:
`AffineAlignedFirstNormalTubeCell.lintegral_gaussianPhysical_le_normalConstant_mul_sliceCharge`.

Verification command:

```text
lake env lean Research/NoiseSelectedRectification/G2_2AffineAlignedGaussianNormalTube20260924.lean
```

Result: exit `0`.  Trusted axioms are exactly `propext`,
`Classical.choice`, and `Quot.sound`.

Verified scope: the exact aligned physical inverse-COV equality now feeds the
exact same-cell/same-child normal-tube charge theorem without a caller-supplied
COV equation.  Cylinder, live/frozen envelope, normal integral, local
regularity/integrability, and base-weight domination remain explicit.
