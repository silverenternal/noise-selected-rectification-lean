# G1-2 periodic sheet product saturation

Date: 2026-09-15

Status: **kernel-checked positive model-specific geometry.**

`P2NSRSPeriodicSheetProductSaturation.lean` uses the displayed periodic
sheet coordinate `(x,y) -> (y,x)`.  It proves that the actual sheet tube is
exactly the image of `[-1/2,1/2] x univ`, that its normal sections equal the
same literal physical base inside the normal window and are empty outside,
and that each point of this product has a unique actual sheet allocation
owner.

This realizes the geometric product-saturation target for the explicit
periodic sheet.  The displayed coordinate has not been identified with the
abstract NSR-S rank-selected inverse chart, so this result cannot be applied
directly to the abstract charge theorem and does not promote G1-2/G2-2.

```sh
lake build Research.NoiseSelectedRectification.P2NSRSPeriodicSheetProductSaturation
lake env lean scripts/NSRTrustedBoundary.lean
```
