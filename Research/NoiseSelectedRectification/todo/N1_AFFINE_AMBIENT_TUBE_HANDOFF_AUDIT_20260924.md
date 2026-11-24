# N1 affine ambient normal-tube handoff typed audit (2026-09-24)

## Disposition

**Blocked at the first same-source equality.**  This is a typed obstruction,
not a missing estimate.  No theorem was added and no tail, coarea, posterior,
or NSR-S status changes.

## First mismatch: integration domain and coordinate map

The completed raw ambient tube theorem has literal left side

```lean
∫⁻ z in affineExplicitRawRectangle R S, affineExplicitRawDensity z ∂volume
```

where the set is the inverse image under
`affineSheetGlobalProductCoordinate : Plane → ℝ × ℝ` of a raw product
rectangle.  Its proof uses the global inverse
`affineSheetGlobalProductCoordinateInv`.

The selected/canonical RN theorem instead has source measure

```lean
(volume.restrict C).withDensity J
```

where

```lean
C = e ⁻¹' (chart '' cell)
T w = WithLp.ofLp (e w)
```

and transports it to
`canonicalOwnedCoordinateSubcell ... cell`.  Here `e` and `chart` are the
actual derivative equivalence and strict-IFT selected chart at a fixed
centre.  The selected square provides `cell ⊆ chart.source`; it does **not**
prove

```lean
affineExplicitRawRectangle R S = cell
```

or an equality/restriction map between `affineSheetGlobalProductCoordinate`
and `T`.  The global-chart countermodel
`G2_2AffineGlobalChartCanonicalBridgeObstruction20260924` rules out deriving
selected-source containment merely from global-chart validity.

## Second mismatch: live density

Even after supplying a common cell, the RN result transports the Haar factor
`J`, while the raw tube uses `affineExplicitRawDensity`.  The nearest exact
conditional equality is

```lean
frozenHaarPulledProductDensity_eq_affineRaw_of_live_eq_seed
  (hrho : ∀ w ∈ cell, rho w = affineRawFrozenSeed e w)
```

from `G2_2AffineRawFrozenSeedBridge20260924`.  No affine selected-source
producer proves `hrho` for the live inverse-COV density.  The formal theorem
`normal_tangent_envelope_does_not_identify_density` in
`G2_2AffineRawFrozenDensityIdentificationObstruction20260924` establishes that a common normal-times-base envelope cannot provide
such an equality.

## Third mismatch: base and charge

The raw right side is

```lean
affinePhysicalRectangleSameChildSliceCharge R S
= ∫⁻ t in affinePhysicalRectangleZeroNormalSection R S,
    affineBaseWeight t ∂volume.
```

The canonical consumer requires instead

```lean
∫⁻ t in canonicalOwnedBaseFootprint data hclean x cell, baseWeight t ∂volume
  ≤ sliceCharge q data hclean howner hnonescape hne stratumDim n.
```

The N1 finite-charge output measures `H¹ (affineJointImage A ... (i,k))` on a
zero fibre.  It names neither raw section nor canonical footprint, and has no
weighted measure map to either.  `N1AffineCrossIndexedSliceCharge20260924`
only proves the reverse kind of source-side lower charging inequality for an
already specified cross-image.  Therefore it cannot serve as the base-charge
premise of the ambient tube consumer.

## Exact re-entry

The registered theorem
`lintegral_cell_le_normalConstant_mul_canonicalSliceCharge_of_frozenHaar_envelope`
is the smallest valid composition once all four common-source contract clauses
in the blueprint have been proved.  Until then the raw tube, RN transport,
and finite cross-indexed charge remain independent certified atoms.
