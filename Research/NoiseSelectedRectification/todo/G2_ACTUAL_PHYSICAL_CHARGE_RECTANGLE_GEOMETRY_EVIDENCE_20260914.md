# G2 actual physical charge rectangle geometry evidence

Status: **completed local export**.

`P2ActualPhysicalChargePrelude.exists_actualPhysicalRectangle_eventually_mass_le_sliceCharge_with_chartGeometry`
returns the same positive-radius local rectangle as the physical
mass-to-slice-charge bound, together with:

- compactness and Borel measurability of the selected coordinate-product
  rectangle;
- containment in the selected Euclidean product-chart target;
- equality of the local inverse with that chart inverse on the full closed
  rectangle; and
- pointwise `C^1` regularity of the local inverse there.

These are the exact local hypotheses consumed by
`isCompact_euclideanLocalInverse_image_of_isCompact` and
`measurableSet_euclideanLocalInverse_image` to obtain compactness and Borel
measurability of the physical rectangle image. The endpoint retains the
existing eventual physical mass bound by twice its positive literal slice
charge coefficient. It introduces no assumptions and does not supply the
open global allocation-to-physical-rectangle redistribution.

Verification: `lake build
Research.NoiseSelectedRectification.P2ActualPhysicalChargePrelude`; the axiom
print for the new endpoint contains only `propext`, `Classical.choice`, and
`Quot.sound`.
