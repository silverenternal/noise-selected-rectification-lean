# Affine same-cell base-footprint transport audit (2026-09-24)

## Scope and disposition

This audit isolates only the base-footprint premise of a **single physical
normal tube**.  It asks whether the raw affine rectangle's zero-normal section
can be identified, as a set or by a transported measure, with the
`canonicalOwnedBaseFootprint` and then with the same canonical child's
`sliceCharge`.

**Disposition: blocked.**  The repository proves exact raw same-child section
facts and exact cross-indexed zero-slice charging facts, but no declaration
connects their underlying cells.  In particular, the global displayed affine
coordinate cannot supply the missing canonical physical cell.

## Kernel-checked facts that do exist

| layer | object and checked result | reference measure / cell |
|---|---|---|
| raw tube | `affinePhysicalRectangleZeroNormalSection R S = Icc (-S) S` for `0 ≤ R` | the one `StrictPhysicalTubeAllocation (ℝ × ℝ) Unit` child |
| raw tube | `affinePhysicalRectangleSameChildSliceCharge R S = ofReal (2*S)` for nonnegative radii | `∫⁻ t in Icc (-S) S, affineBaseWeight t ∂volume` |
| ambient raw coordinate | `affineExplicitRawRectangle R S` has exact product-volume mass transport | the global displayed-coordinate pullback only |
| affine cross-image | `affineJointCell_area_le_sameCanonical_sliceCharge` charges `(anchored i, canonical k)` | actual zero-slice area of the cross-image versus canonical child `k`'s intrinsic `sliceCharge` |

The first two statements are genuinely same-child: their section is defined
from the allocated raw rectangle itself.  The third preserves ambient Lebesgue
volume under the explicit global coordinate inverse, but it transports neither
a selected local-COV source nor a canonical footprint.  The fourth is already
the valid zero-fibre charging route, but it begins with an independently
supplied continuous anchored allocation and canonical child.

## The exact object mismatch

The finite-linear normal-tube consumer requires

```lean
∫⁻ t in canonicalOwnedBaseFootprint data hclean x cell, baseWeight t ∂volume
  ≤ sliceCharge q data hclean howner hnonescape hne stratumDim n
```

where `canonicalOwnedBaseFootprint data hclean x cell` is a subset of the
kernel of the derivative at the selected point `x`, formed from the *ambient*
`cell`.  Its target `sliceCharge ... n` is the intrinsic measure of
`nearLevelCanonicalAllocatedStratumSlice ... n`, namely a least-index
canonical allocated ambient cell intersected with its labelled zero stratum.

The raw section instead has type `Set ℝ` and is

```lean
{t | (0, t) ∈ (affinePhysicalRectangleAllocation R S).allocated}.
```

It carries the specifically chosen weighted Lebesgue measure
`affineBaseWeight · volume`.  No equality, inclusion, image/preimage theorem,
or `MeasurePreserving`/`Measure.map` theorem names a common raw child and
canonical allocated cell.  Nor is there a theorem calibrating that raw
weighted one-dimensional measure to the canonical intrinsic measure.

`affineExplicitRawRectangle_eq_globalInv_image` is deliberately insufficient:
it identifies a raw product rectangle with an ambient pullback through
`affineSheetGlobalProductCoordinateInv`, while
`G2_2AffineGlobalChartCanonicalBridgeObstruction20260924` proves that global
chart validity cannot be substituted for selected-source containment.  Using
this equality to declare a canonical cell or footprint would therefore create
the forbidden global-chart reassembly.

## Smallest valid re-entry contract

The missing producer can be no weaker than the following same-cell data.

1. Select one actual canonical allocated ambient child `cell` and prove that
   the physical tube being integrated is that child (or a specified allocated
   restriction of it), with selected-source containment.
2. Give an explicit map from the raw zero-normal section to
   `canonicalOwnedBaseFootprint ... cell`, with a set equality/image identity.
3. Prove the associated weighted measure transport, including the comparison
   between `affineBaseWeight · volume` and the intrinsic measure defining that
   child's `sliceCharge`.

Only then can the displayed base-footprint inequality be instantiated.  This
audit makes no claim about frozen-Haar density, tail/coarea, posterior, or
global image reassembly.

## Focused replay

Run from the repository root:

```sh
lake env lean Research/NoiseSelectedRectification/G2_2AffinePhysicalRectangleSliceCharge20260923.lean
lake env lean Research/NoiseSelectedRectification/G2_2AffineAmbientRawNormalTubeCOV20260924.lean
lake env lean Research/NoiseSelectedRectification/N1AffineCrossIndexedSliceCharge20260924.lean
```

All three replays pass.  Their exported declarations report only the standard
Lean axioms `propext`, `Classical.choice`, and `Quot.sound`.
