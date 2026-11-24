# N1 affine ambient normal-tube handoff blueprint (2026-09-24)

## Goal

Attempt the smallest admissible handoff from the completed affine
cross-indexed source-area budget and the selected-square frozen
Radon--Nikodym/product transport to a same-cell ambient normal-tube
inequality.  The desired consumer shape is exactly

```lean
∫⁻ y in cell, physicalWeight y ∂volume ≤
  normalConstant * sliceCharge q data hclean howner hnonescape hne stratumDim n
```

for one *common* selected canonical cell.

## Existing endpoints

* `N1AffineBudgetFiniteChargeComposition20260924` proves finiteness of
  `∑' (i,k), c i * H¹ (affineJointImage A hnonescape hne (i,k))`.
* `G2_2AffineAmbientRawNormalTubeCOV20260924` proves the genuine ambient raw
  rectangle estimate with domain `affineExplicitRawRectangle R S`, density
  `affineExplicitRawDensity`, and raw section charge
  `affinePhysicalRectangleSameChildSliceCharge R S`.
* `G2_2AffineSelectedSquareCanonicalRNProduct20260924` transports
  `(volume.restrict C).withDensity J` to product volume on the canonical
  footprint of one selected square.
* `G2_2FrozenHaarCoupledNormalTube20260923` is the smallest existing
  conditional consumer: it accepts a same `cell`, an exact physical-to-frozen
  COV equality, a cylinder, an envelope, and a base-footprint-to-`sliceCharge`
  inequality.

## Required common-source contract

A new producer must supply all of the following for the same centre, cell and
canonical child:

1. an equality (or restriction identity) between the raw physical tube and
   the selected `cell`, together with selected-source containment;
2. an equality between the actual physical density and the frozen-Haar
   pullback on that cell;
3. a normal-cylinder identity for that same cell; and
4. weighted transport from its canonical base footprint to that same child's
   `sliceCharge`, with an allocation/reassembly statement if cross indices
   remain.

No raw/global coordinate identity, reference-measure RN equality, or
zero-fibre area budget alone substitutes for any of these clauses.
