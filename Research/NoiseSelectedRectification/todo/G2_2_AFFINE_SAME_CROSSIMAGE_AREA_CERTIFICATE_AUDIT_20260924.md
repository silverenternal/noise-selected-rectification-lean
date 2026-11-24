# G2-2 affine same-cross-image area-certificate audit (2026-09-24)

## Exact-object audit

The proved source measure is

```text
volume.restrict (canonicalOwnedBaseFootprint ... center_i cell)
```

and the map is the literal

```text
actualZeroSlice ... center_i.
```

The target measure is

```text
(euclideanHausdorffMeasure 1).restrict
  (affineJointImage A hnonescape hne (i,k)).
```

No centre, map, measure, allocation, or index is changed in the proof.

## Retained certificate audit

`AffineSameCrossImageAreaCertificate` retains exactly three facts:

1. the exact footprint is Borel;
2. it lies in the exact tangent cross-cell `(i,k)`;
3. every Borel subcell has source `volume` equal to ambient `H¹` of its
   image under the exact actual zero slice.

Item 3 is the subcell form needed to compare measures.  Equality of total
mass alone would not control arbitrary measurable target sets.

## Proof audit

For each measurable ambient target `S`, the proof uses

```text
C = footprint ∩ actualZeroSlice ⁻¹' S.
```

The allocation's retained `ContinuousOn` field makes `C` Borel.  The
certificate rewrites the source mass of `C` as `H¹` of its image.  Exact
same-child incidence places that image in
`S ∩ affineJointImage(i,k)`.  Measure monotonicity then proves the desired
restricted pushforward domination.

## Relationship to existing affine area work

`exists_owned_actualZeroSlice_area_formula` supplies a local formula with
source `euclideanHausdorffMeasure (finrank tangent)` and the actual tangent
Jacobian.  Mathlib supplies
`InnerProductSpace.euclideanHausdorffMeasure_eq_volume`.  For the affine
calibration, tangent dimension one and unit tangent Jacobian would therefore
instantiate the certificate on a footprint retained inside the theorem's
local ball.

The current `ContinuousFloorRefinedAnchoredSliceAllocation` retains only

```text
continuousOn_actualZeroSlice
```

in addition to the older allocation.  It does not retain the local ball,
subcell area identity, or tangent Jacobian identity.  The proved certificate
is the minimal typed extension needed to carry that information through the
allocation layer.

The already proved affine **normal** Gram identity is not a substitute: the
area formula here uses `normalGramFactor (actualTangentMap ...)`, i.e. the
tangent slice derivative.

## Status

`passed`:

* retained exact subcell area certificate ⇒ exact pushforward domination;
* retained certificate ⇒ the literal footprint-to-cross-image area bound.
* retained certificate plus the existing pointwise coefficient floor ⇒ the
  literal same-`k` canonical `sliceCharge` bound.

`blocked`:

* construction of this certificate for the current existentially produced
  allocation, because the producer drops its local radius and tangent
  Jacobian/area payload before returning `A`.

No general G2 theorem or unconditional area claim is promoted.
