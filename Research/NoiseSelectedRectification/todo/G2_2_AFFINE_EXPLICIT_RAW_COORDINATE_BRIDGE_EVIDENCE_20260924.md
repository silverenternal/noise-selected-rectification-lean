# G2-2 affine explicit-COV → raw-coordinate bridge evidence (2026-09-24)

## Question

What is the first bridge from `G2_2ExplicitChartCOVConsumer20260924` to the
concrete affine raw rectangle that is valid without treating its raw density
or same-child charge as canonical NSR-S objects?

## Kernel-checked atoms

`G2_2AffineExplicitRawCoordinateBridge20260924.lean` now proves the following
separate facts.

1. The displayed affine normal/tangent coordinate

   ```lean
   affineSheetGlobalProductCoordinate : NSRSAmbient 2 → ℝ × ℝ
   ```

   has explicit inverse `affineSheetGlobalProductCoordinateInv`; the inverse
   preserves Lebesgue volume.  The proof factors it as the coordinate swap
   followed by `pairToPlane`, proving the swap's product-volume preservation
   and then composing it with the already checked finite-dimensional
   `pairToPlane` transport.

2. The raw rectangle has an exact ambient pullback:

   ```lean
   affineExplicitRawRectangle R S =
     affineSheetGlobalProductCoordinateInv '' affinePhysicalRectangle R S
   ```

   It is Borel, since the explicit coordinate is continuous.

3. The displayed raw coupled density has a literal ambient spelling

   ```lean
   affineExplicitRawDensity z =
     affineCoupledDensity
       (affineSheetGlobalProductCoordinate z).1
       (affineSheetGlobalProductCoordinate z).2.
   ```

4. That Borel ambient pullback cell can be passed to the explicit identity
   square-COV consumer, producing its exact ambient real-integral COV
   identity.

These are coordinate, measure, and rectangle atoms.  In particular the
measure-preservation statement prevents a later affine calculation from
silently changing the declared product Lebesgue reference while transporting
from displayed `(normal,tangent)` coordinates into `NSRSAmbient 2`.

## Boundary of the result

The COV statement is only the identity-chart **ambient real integral**
formula.  It does not establish an equality of either weighted measure or
`withDensity` measure.  It does not identify `affineExplicitRawDensity` with
`frozenHaarPulledProductDensity e rho`, because no `e`, live `rho`, inverse
Jacobian, canonical source, or frozen-Haar pullback equality has been given.

Likewise `affineExplicitRawRectangle` is an explicit global-chart pullback;
it has not been shown to be a selected-source `canonicalPhysicalRegion`, a
canonical owned COV cell, or an `IsCylindricalNormalDomain`.  Its raw
same-child section charge is still distinct from literal least-index
canonical `sliceCharge`.

Thus this evidence closes neither canonical nonescape nor any of the four
interfaces recorded in
`G2_2_AFFINE_RAW_FROZEN_HAAR_INTERFACE_AUDIT_20260924.md`.  It supplies the
first reusable coordinate/volume premise that a future *explicitly supplied*
live-density and canonical-allocation bridge would need.  It gives no
NSR-S, posterior, tail, BL, PDE, priority, or manuscript claim.

## Re-entry blueprint

A genuine next bridge must supply all of the following against the same
objects, in this order:

1. selected canonical nonescape and a concrete canonical owned physical cell;
2. an equality/incidence theorem between that cell and an appropriate portion
   of `affineExplicitRawRectangle`;
3. the pointwise equality of the supplied live frozen-Haar pullback density,
   including the inverse-Jacobian and Haar factor, with the displayed affine
   density; and
4. a base-footprint inequality to the *same* canonical `sliceCharge`.

Only after those four facts can the finite-linear canonical charge consumer
be used.  The existing global-chart/selected-source obstruction continues to
rule out implicit substitution for step 1 or 2.

## Focused replay

```sh
cd /home/hugo/codes/noise-selected-rectification-lean
lake env lean Research/NoiseSelectedRectification/G2_2AffineExplicitRawCoordinateBridge20260924.lean
lake build Research.NoiseSelectedRectification.G2_2AffineExplicitRawCoordinateBridge20260924
lake env lean scripts/NSRTrustedBoundary.lean
bash scripts/check_nsr_trusted_boundary.sh
```

The module contains `#print axioms` for every exported atom.  All are limited
to `propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` is reachable.
