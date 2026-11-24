# G2-2 affine same-cross-image area-certificate blueprint (2026-09-24)

## Human statement

For the exact footprint `F` at anchored centre `i`, retain the part of the
local area theorem that the present allocation structure drops: every Borel
subcell `s ⊆ F` has

```text
volume s = H¹ (actualZeroSlice ... center_i '' s).
```

Together with the exact incidence

```text
F ⊆ affineJointCell A (affineCanonicalChild hnonescape hne) i k,
```

this subcell formula implies the measure-level statement

```text
Measure.map actualZeroSlice (volume.restrict F)
  ≤ H¹.restrict (affineJointImage A hnonescape hne (i,k)).
```

This is the exact producer required by the previously proved
`volume_baseFootprint_le_same_affineJointImage_of_map_le` consumer.
It then composes with the existing coefficient bound and same-child charge
consumer, yielding the weighted footprint bound by the literal canonical
`sliceCharge ... k` under this one certificate.

## Atomic proof

For a Borel ambient target `S`, set `C := F ∩ actualZeroSlice ⁻¹' S`.

1. `F` is Borel and `actualZeroSlice` is continuous on `F`, so `C` is Borel.
2. Evaluate `Measure.map` on `S`; the result is `volume C`.
3. The retained subcell area formula rewrites `volume C` as
   `H¹ (actualZeroSlice '' C)`.
4. Same-child incidence gives
   `actualZeroSlice '' C ⊆ affineJointImage(i,k) ∩ S`.
5. Measure monotonicity gives the restricted-target bound.

## Minimal retained certificate

`AffineSameCrossImageAreaCertificate` contains only:

* Borelness of the literal footprint;
* literal footprint-to-`affineJointCell(i,k)` incidence;
* the exact subcell area identity above.

Continuity is not duplicated because it is already a field of
`ContinuousFloorRefinedAnchoredSliceAllocation`.

The certificate is intentionally phrased using `volume` and ambient `H¹`,
the two measures required by the downstream theorem.  An affine producer may
construct its subcell field from `exists_owned_actualZeroSlice_area_formula`,
`InnerProductSpace.euclideanHausdorffMeasure_eq_volume`, tangent dimension one,
and the unit tangent Jacobian.  Those data are not retained in the current
allocation structure.

## Failure gate

Image containment alone cannot prove pushforward domination: a continuous map
may expand one-dimensional volume.  If no exact subcell area/Jacobian datum is
retained, the producer remains `blocked`; whole-fibre reassembly and the
normal Gram identity cannot substitute for the tangent Jacobian.
