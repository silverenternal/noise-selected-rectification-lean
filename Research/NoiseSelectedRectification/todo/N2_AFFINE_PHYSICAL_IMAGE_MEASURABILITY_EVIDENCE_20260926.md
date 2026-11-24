# N2 affine physical image measurability (2026-09-26)

Implemented and focused-compiled
`N2AffinePhysicalImageMeasurability20260926.lean`.

The theorems
`measurableSet_image_affineConcreteFibrewisePhysicalCell` and
`measurableSet_iUnion_image_affineConcreteFibrewisePhysicalCell` rewrite the exact
promoted affine image as
`affineUniformNormalWindow R ×ˢ affineEncodedJointImageTangentBase ... n`
using `N2PromotedAffineCellImageIdentification20260926`, then applies product
measurability; the second theorem assembles the countable image union.  The declarations are kernel-checked (only Lean's standard
`propext`, `Classical.choice`, and `Quot.sound` axioms occur).

This is an affine positive-instance image-measurability atom.  It does not
assert image measurability for generic disjointified N2 cells and does not
remove the generic image-identification/COV transport blocker.

Focused command:

```text
lake env lean Research/NoiseSelectedRectification/N2AffinePhysicalImageMeasurability20260926.lean
```

The module also proves `pairwiseDisjoint_image_affineConcreteFibrewisePhysicalCell`.
The explicit chart left inverse gives injectivity on the affine calibration, so
source-cell disjointness transfers to image-cell disjointness. This remains an
affine positive-instance result and does not provide injectivity for the generic
promoted allocation.

Finally, `volume_iUnion_image_affineConcreteFibrewisePhysicalCell_eq_tsum`
combines image measurability and pairwise disjointness into an exact ambient
Lebesgue-volume reassembly identity for the affine image cells. This is a
positive affine calibration result and does not upgrade the generic allocation
to an ENNReal/Hausdorff transport theorem.

`iUnion_image_affineConcreteFibrewisePhysicalCell_eq_window_prod_univ` further
identifies the union of all affine image cells with the full normal-window
rectangle times the tangent axis. The proof uses the existing full-cylinder
source identity and the explicit chart right inverse. It remains an affine
positive-instance identity, not a generic promoted-allocation image theorem.
