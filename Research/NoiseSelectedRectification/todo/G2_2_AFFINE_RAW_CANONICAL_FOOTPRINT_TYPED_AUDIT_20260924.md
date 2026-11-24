# G2-2 affine raw/canonical same-cell footprint typed audit (2026-09-24)

## Objects compared

1. `affineSheetGlobalProductCoordinate` is a global explicit bijection
   `Plane ↔ ℝ × ℝ`; its raw tube is
   `affineExplicitRawRectangle R S`, with ambient Lebesgue `volume`.
2. `G2_2AffineAmbientRawNormalTubeCOV20260924` transports that exact raw
   rectangle to the product rectangle and bounds it by
   `affinePhysicalRectangleSameChildSliceCharge R S`.
3. The tail consumer
   `G2_2NormalTubeSameCellChargeBridge20260921` instead requires an actual
   `IsCanonicalOwnedCOVCell`, a cell subset of its
   `localCOVCellSource`, its `canonicalOwnedCoordinateSubcell` in the
   centre's `SourceNormal × SourceTangent` derivative spaces, cylindrical
   containment, and a bound by the literal allocated `sliceCharge ... n`.

These types are not definitionally equal: raw coordinates use `ℝ × ℝ` and
product Lebesgue measure; the consumer uses a centre-dependent derivative
kernel/tangent type and caller-supplied `mu.prod nu`, then charges a separate
canonical allocated slice.

## Exact valid result

The raw ambient COV equality and its raw same-rectangle charge bound are
already kernel checked.  `G2_2AffineRawFrozenSeedBridge20260924` additionally
shows the density equality available after supplying a frozen Haar seed.  No
registered theorem supplies a map from the raw rectangle to the selected
strict-IFT coordinate subcell, source containment for that rectangle, a
measure identification, or raw-charge-to-canonical-`sliceCharge` transport.

## Minimal obstruction

`P2AllocatedRectangleLocalCOVContainmentObstruction` proves target
containment plus literal inverse agreement does not imply containment in a
selected source.  The raw affine global chart supplies the former kind of
data; the tail consumer needs the latter.  Separately,
`P2LeastIndexOwnTraceProductSaturationCountermodel` proves disjointified
allocation alone need not provide an own-trace product footprint.  Thus neither
available raw coordinate transport nor allocation algebra can fill the
same-cell consumer arguments.

## Disposition

**Blocked at typed interfaces.** The next admissible producer must provide,
for one explicit raw selected-source cell, all of: selected-source containment,
a map/equality from its raw section to the same centre's canonical derivative
kernel footprint, product-measure transport, and literal canonical
`sliceCharge` domination.  Do not infer any of these from the global affine
coordinate, local strict-IFT openness, target containment, or a raw charge.
