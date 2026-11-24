# N1 intrinsic-charge to physical tail-consumer boundary (2026-09-24)

## Result

`N1AffineCrossIndexedOneTimeIntrinsicCharge20260924` is a complete
zero-fibre accounting result, but it has no strict producer for the first
physical premise accepted by the N1/N2 tail consumer.  No consumer theorem is
added here.

Its output is

```text
Σ' (i,k), c(i) * H¹(affineJointImage(A, hnonescape, hne, (i,k)))
  ≤ intrinsicMeasure(q, affineSheet, affineSheetStratumDim, zeroFibre).
```

The nearest tail endpoint,
`G2_2ActualTailNormalTubeComposition20260921.
uniform_actualResidualNearLevelTail_of_ENNReal_normalTube_charge`, instead
requires, for every canonical allocated ambient cell `n`,

```text
∫⁻ z in nearLevelCanonicalAllocatedCell(..., n), physicalWeight(parameter,z) dvol
  ≤ normalConstant * sliceCharge(..., n).
```

The N1 result supplies neither the ambient integration set and density on the
left nor the canonical `sliceCharge` on the right.  In particular, a
zero-fibre charge cannot be read as ambient mass, a tube COV, a tail, or a
posterior assertion.

## Existing strict pieces

| Interface | Certified statement | Why it stops |
| --- | --- | --- |
| Raw ambient tube COV | `G2_2AffineAmbientRawNormalTubeCOV20260924.lintegral_affineExplicitRawRectangle_eq_product` transports the explicit rectangle and `affineExplicitRawDensity` through a volume-preserving global inverse. | Its source is `affineExplicitRawRectangle R S`, not `nearLevelCanonicalAllocatedCell`. |
| Raw same-child bound | `...lintegral_affineExplicitRawRectangle_le_normal_mul_rawSameChildCharge` bounds that raw mass by the raw zero-normal section charge. | `affinePhysicalRectangleSameChildSliceCharge R S` is not NSR-S `sliceCharge`, nor an N1 cross-image charge. |
| Canonical frozen-Haar COV | `G2_2FrozenHaarGaussianDensityMatch20260923.lintegral_refinedSubcell_gaussianPhysical_eq_frozenHaarProduct` gives a canonical product integral when its selected-chart, window, inverse, integrability, and product-subcell premises are supplied. | No affine raw rectangle is identified with that selected subcell or its frozen density. |
| Canonical tail transport | `G2_2ActualTailNormalTubeComposition20260921` consumes one same-cell inequality for every allocated ambient canonical cell. | It cannot manufacture those inequalities from source-side area accounting. |

## Earliest missing physical boundary

The first missing producer is a **same-cell physical tube transport** for the
cross-indexed pieces.  For an ambient allocated cell (or a Borel partition of
one), it must provide all of the following with common indices:

1. a selected strict-IFT source containment and a normal×base COV domain;
2. an equality between the actual ambient physical density and the pulled
   frozen-Haar density used by the canonical COV theorem;
3. an equality or controlled allocation from its base footprint/zero-normal
   section to `affineJointImage(A, hnonescape, hne,(i,k))`; and
4. an allocation/reassembly statement showing that these physical pieces are
   exactly the relevant `nearLevelCanonicalAllocatedCell` (without overlap).

Only after these data are available can the raw normal envelope turn the N1
terms `c(i) * H¹(affineJointImage ...)` into a physical mass bound and feed a
tail consumer.  The required theorem is stronger than merely a local chart
or a product-coordinate COV: it identifies the **same physical cell, density,
and base charge** on both sides.

## Minimal independently certified obstructions

* `G2_2AffineGlobalChartCanonicalBridgeObstruction20260924` proves that a
  global explicit affine chart does not entail containment in an independently
  selected strict-IFT source.  The raw global-coordinate COV therefore cannot
  be substituted for item 1.
* `G2_2AffineRawFrozenDensityIdentificationObstruction20260924` proves that
  the common normal-times-base envelope does not identify a density.  The raw
  coupled density therefore cannot be substituted for item 2.

The available `G2_2AffineSelectedSourceLocalBall20260924` only gives a
point-dependent positive selected-source ball.  It supplies neither the
uniform grid/allocation needed for item 4 nor the density/base identifications
in items 2--3.

## Reproducible checks

```sh
lake build Research.NoiseSelectedRectification.N1AffineCrossIndexedOneTimeIntrinsicCharge20260924
lake build Research.NoiseSelectedRectification.G2_2AffineAmbientRawNormalTubeCOV20260924
lake build Research.NoiseSelectedRectification.G2_2FrozenHaarCoupledNormalTube20260923
lake build Research.NoiseSelectedRectification.G2_2ActualTailNormalTubeComposition20260921
```
