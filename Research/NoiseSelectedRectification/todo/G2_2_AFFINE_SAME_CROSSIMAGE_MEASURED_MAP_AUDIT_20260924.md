# G2-2 affine same-cross-image measured-map audit (2026-09-24)

## Scope audited

The audited consumer is
`G2_2AffineBaseFootprintAreaChargeMiddleware20260924`.  Its open premise is

```text
volume (canonicalOwnedBaseFootprint ... x cell)
  ≤ euclideanHausdorffMeasure 1 (affineJointImage A ... (i,k)).
```

The source uses `volume` on the derivative-kernel subtype at caller-selected
`x`; the target uses ambient `H¹` on `Plane` and the anchored centre selected by
`A` at index `i`.

## Exact-object findings

1. In the old consumer, `x` and `cell` are independent of `A`, `i`, and `k`.
   Therefore the displayed comparison has no derivable same-child incidence.
2. `affineJointImage A ... (i,k)` is definitionally the image of
   `affineJointCell A ... i k` by `actualZeroSlice` at the exact centre
   `A.allocation.anchored.center i`.
3. `affineJointCell ... i k` is a subset of the anchored tangent cell.
4. `ContinuousFloorRefinedAnchoredSliceAllocation` retains continuity of the
   same `actualZeroSlice` on that anchored tangent cell.  It does not retain
   the local radius, derivative identity, Jacobian-one identity, or per-subcell
   area formula used by its existential producer.
5. Whole-zero-fibre image reassembly cannot replace item 1: it gives a union
   across `(i,k)`, not membership in the requested child.

## Proved atom

`G2_2AffineSameCrossImageMeasuredMap20260924.lean` proves, under the literal
incidence `F ⊆ affineJointCell ... i k` and Borelness of `F`:

* `actualZeroSlice` is `AEMeasurable` for the exact measure
  `volume.restrict F`;
* `actualZeroSlice '' F ⊆ affineJointImage A ... (i,k)`.
* domination of the exact pushforward measure by
  `H¹.restrict (affineJointImage ... (i,k))` implies the literal unweighted
  area premise required by the existing charge consumer.

The map, source set, target image, centre, allocation, and both indices agree
literally throughout.

## Remaining earliest blockers

The area premise remains `blocked`, split into two independent atoms:

1. **same-child incidence construction:** derive
   `canonicalOwnedBaseFootprint ... center cell ⊆ affineJointCell ... i k`
   from a producer that retains a compatible local cell;
2. **area transport:** retain or reprove the one-dimensional area formula for
   `actualZeroSlice` on that exact footprint, including the needed Jacobian
   bound, to prove the now-exposed pushforward domination (unit Jacobian in
   the affine calibration would suffice).

The present allocation structure exposes neither datum.  Adding an
unconditional theorem would silently connect independent `cell/x` data to a
labelled `(i,k)` and is therefore retired.

## Status boundary

`passed`: same-object a.e.-measurable map and image incidence, conditional on
the explicit same-child inclusion, plus the exact map-domination-to-area
consumer.

`blocked`: construction of that inclusion and the `volume`-to-ambient-`H¹`
comparison.  No G2 theorem, `sliceCharge` theorem, or global NSR-S claim is
promoted by this atom.
