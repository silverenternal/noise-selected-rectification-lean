# N1 affine ambient raw normal-tube COV blueprint (2026-09-24)

## Exact target

Transport the concrete affine coupled normal-by-tangent rectangle from literal
product Lebesgue coordinates into `NSRSAmbient 2`, then inherit its already
proved normal-window-times-zero-section-charge estimate:

```text
∫_{ambientRawRectangle(R,S)} ambientRawDensity dvol
 = ∫_{[-R,R]×[-S,S]} coupledDensity d(vol×vol)
 ≤ (2R) · rawSameChildZeroNormalSectionCharge(R,S).
```

## Inputs

1. `affineSheetGlobalProductCoordinateInv` is an explicit global inverse and
   `measurePreserving_affineSheetGlobalProductCoordinateInv` proves its
   volume preservation.
2. `affineExplicitRawRectangle` is the inverse image of the literal product
   rectangle, and `affineExplicitRawDensity` is its literal density pullback.
3. The existing raw affine rectangle theorem bounds product-coordinate mass
   by `ENNReal.ofReal (2 * R)` times that same child's zero-normal-section
   charge.

## Falsification / semantic boundary

The target must not use global-coordinate invertibility as a replacement for
strict-IFT selected-source containment.  Nor can an envelope identify the
raw coupled density with `frozenHaarPulledProductDensity`.  Existing Lean
countermodels certify both failures:

- `G2_2AffineGlobalChartCanonicalBridgeObstruction20260924`;
- `G2_2AffineRawFrozenDensityIdentificationObstruction20260924`.

Therefore a passed atom may only be an ambient **raw-coordinate** tube COV.
It cannot turn the cross-indexed `actualZeroSlice` charge from
`N1AffineCrossIndexedSliceCharge20260924` into a canonical ambient Gaussian
mass bound.  That further step needs a common selected source/canonical
allocated ambient cell, a frozen-Haar density identification, and a
base-footprint identification.
