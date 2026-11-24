# N2 promoted affine cell image identification (2026-09-26)

## Lean artifact

`Research.NoiseSelectedRectification.N2PromotedAffineCellImageIdentification20260926`

declares and kernel-checks:

* `image_affineConcreteFibrewisePhysicalCell_eq_window_prod_base`;
* `affineConcreteFibrewisePhysicalCell_eq_inverse_image_window_prod_base`.

For the concrete affine promoted family, the physical cell is literally the
preimage under `affineExplicitProductChart q` of one fixed normal window times
the indexed tangent base.  Its chart image is exactly

```text
affineUniformNormalWindow R ×ˢ affineEncodedJointImageTangentBase A ... n.
```

The proof uses the existing global left/right inverse identities for the
explicit affine chart and the already proved pairwise disjointness of the
encoded tangent bases.  Consequently ordered `disjointifyCover` is the
identity on this family; no image shape is inferred merely from measurability.

## Verification

```text
lake env lean Research/NoiseSelectedRectification/N2PromotedAffineCellImageIdentification20260926.lean
```

passes.  The two printed axiom lists contain only Lean foundation axioms
(`propext`, `Classical.choice`, `Quot.sound`), with no `sorryAx`.

## Scope boundary

This is an actual affine promoted calibration cell, not a generic theorem for
`nearLevelCanonicalAllocatedCell`.  The latter remains only a measurable
subset of a canonical source and has no exported inverse-chart agreement;
the obstruction recorded in
`P2_PROMOTED_ALLOCATION_COV_IMAGE_OBSTRUCTION_20260925.md` therefore remains
unchanged for the generic allocation.
