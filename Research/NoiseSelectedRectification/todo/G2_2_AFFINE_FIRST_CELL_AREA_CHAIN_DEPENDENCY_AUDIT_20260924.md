# G2-2 affine first-cell area-chain dependency audit (2026-09-24)

## Scope and disposition

This audit checks the literal composition of:

* `G2_2AffineActualTangentJacobian20260924`;
* `G2_2AffineRetainedRadiusAreaCertificate20260924`;
* `G2_2AffineSelectedSquareAnchoredWindowCriterion20260924`;
* `G2_2AffineFirstCellPhysicalBaseRetention20260924`;
* `G2_2AffineSelectedSquareAreaBallShrink20260924`;
* `G2_2AffineSameCrossImageAreaCertificate20260924`.

**Disposition: one atomic producer remains.**  The six modules already close
the local Jacobian, subcell area formula, common-radius shrink, footprint
measurability, anchored tangent-cell incidence, anchored physical-base
incidence, measure-map domination, area domination, and weighted
`sliceCharge` consumption.  They do not produce incidence of the actual slice
image in one canonical child.  A further composition theorem without that
producer would duplicate an existing conditional theorem.

## Literal chain

For one allocation `A` and anchored label `i`,
`exists_local_affineActualZeroSlice_volume_eq_H1` supplies a positive tangent
radius on which every measurable subcell `s` satisfies

```text
volume s = H¹ (actualZeroSlice ... '' s).
```

`exists_affineAnchoredCertifiedAreaWindow` retains this statement as
`AffineAnchoredCertifiedAreaWindow A i`.  No alternate slice map or centre is
introduced.

Given an inverse-agreement neighbourhood, an open ambient cell, and membership
of the same anchored centre in that cell,
`exists_selectedSquare_criterion_and_area_of_open_ambientCell` chooses one
square and proves simultaneously:

```text
AffineSelectedSquareAnchoredWindowCriterion A i W r c δ
MeasurableSet (affineBaseFootprint A cell i)
selectedChart '' cell ⊆ closedBall selectedCentre Warea.radius.
```

The criterion proves, for that same `cell` and `i`,

```text
affineBaseFootprint A cell i ⊆ A.allocation.anchored.tangentCell i

actualZeroSlice ... '' affineBaseFootprint A cell i
  ⊆ canonicalOwnedPhysicalBase ... (A.allocation.anchored.ambientCell i).
```

`AffineFirstAmbientCellNeighborhood A` provides the open/centred hypothesis at
label `0` for the concrete first disjointified ambient cell.  It changes none
of the objects above and gives no fact about the separately constructed
canonical-child partition.

The same payload is packaged by
`AffineSelectedSquareCommonCertifiedWindow`.  Its
`toSameCrossImageAreaCertificate` has exactly one remaining geometric input:

```lean
hchild :
  actualZeroSlice affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      (A.allocation.anchored.center i : Plane) ''
    affineBaseFootprint A H.cell i
    ⊆ affineCanonicalChild hnonescape hne k
```

With this input it produces, without changing `A`, `H.cell`, `i`, `k`, or the
slice map,

```text
AffineSameCrossImageAreaCertificate A hnonescape hne H.cell i k.
```

That certificate already implies all of the following literal conclusions:

```text
Measure.map (affineActualZeroSlice A i)
    (volume.restrict (affineBaseFootprint A H.cell i))
  ≤ H¹.restrict (affineJointImage A hnonescape hne (i, k));

volume (affineBaseFootprint A H.cell i)
  ≤ H¹ (affineJointImage A hnonescape hne (i, k));

∫⁻ t in affineBaseFootprint A H.cell i, baseWeight t ∂volume
  ≤ sliceCharge ... (affineSheetStratumDim k),
```

under the coefficient-floor and pointwise-weight hypotheses of the final
consumer.

## Unique missing producer

The unresolved statement is same-child canonical incidence for the selected
footprint:

```lean
actualZeroSlice affineSheetNSRSSkeleton
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility
    (A.allocation.anchored.center i : Plane) ''
  affineBaseFootprint A cell i
  ⊆ affineCanonicalChild hnonescape hne k
```

Equivalently, an `AnchoredCanonicalSliceBridge` supplies this incidence at
`k = B.canonicalIndex i`.  The theorem
`exists_selectedSquare_sameCrossImageAreaCertificate_of_open_ambientCell`
already performs the complete composition when that bridge is present.

The first-cell fact cannot manufacture the missing statement.  It proves
openness and centre membership for
`A.allocation.anchored.ambientCell 0 = disjointifyCover U 0`; the canonical
child is produced by a different allocation/disjointification.  Membership
in the anchored physical base therefore gives no literal canonical index.
Union coverage can assign individual image points to possibly different
children and is insufficient for containment in one fixed child.

## Required middleware shape

A genuine next producer must connect the two allocations.  Sufficient forms
include either:

1. an `AnchoredCanonicalSliceBridge` for the retained allocation; or
2. a fixed `k` and a relative-neighbourhood statement showing that one
   canonical child contains the actual-slice image near the anchored centre,
   followed by a further shrink of the already selected square.

Any such theorem must preserve the literal centre, actual slice map, selected
footprint, allocation, and canonical index consumed downstream.  Openness of
the anchored cell alone, pointwise union coverage, or an existential child
chosen separately for each image point does not meet the interface.

No new Lean composition module is warranted before this producer exists:
the exact conditional compositions are already
`AffineSelectedSquareCommonCertifiedWindow.toSameCrossImageAreaCertificate`
and
`exists_selectedSquare_sameCrossImageAreaCertificate_of_open_ambientCell`.
