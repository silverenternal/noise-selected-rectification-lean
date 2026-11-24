# G2-1 actual zero-slice area assembly audit (2026-09-18)

Status: **conditional assembly verified; geometric realization remains
blocked**.  This audit records a kernel-checked semantic bridge and the
exact missing premise.  It adds no `sorryAx`, no parent-gate promotion, and
no claim about generic allocated rectangles.

## Replayed declarations

From the Lake root, the following commands exit successfully:

```sh
lake env lean Research/NoiseSelectedRectification/P2NSRSActualZeroSlicePhysicalBaseArea.lean
lake env lean Research/NoiseSelectedRectification/P2NSRSCountableActualZeroSliceAreaAssembly.lean
lake env lean Research/NoiseSelectedRectification/P2NSRSCountableVariableActualZeroSliceAreaAssembly.lean
lake env lean Research/NoiseSelectedRectification/P2NSRSCountableVariableActualZeroSliceCommonRank.lean
lake env lean Research/NoiseSelectedRectification/P2NSRSFixedSourceTangentBallBorelArea.lean
lake env lean Research/NoiseSelectedRectification/P2NSRSAllocatedPieceActualZeroSliceObstruction.lean
lake env lean Research/NoiseSelectedRectification/P2NSRSAllocatedPieceZeroFibreRestriction.lean
```

The printed declarations use only `propext`, `Classical.choice`, and
`Quot.sound`.

## What is now a genuine semantic bridge

`exists_owned_actualZeroSlice_physicalBase_area_formula` identifies the
literal `canonicalOwnedPhysicalBase` of a measurable actual zero-slice image
inside a positive tangent ball with the Hausdorff `n`-measure normal-Gram
integral.  The fixed-source theorem
`exists_countable_actualZeroSlice_physicalBase_area_assembly` then applies
countable one-time physical-base additivity when every allocated piece is
given that same-source image representation.

The stronger variable-chart declaration
`exists_countable_variableActualZeroSlice_physicalBase_area_assembly` permits
source stratum, source point, tangent kernel, and radius to vary by piece.
Its specialization
`exists_countable_variableActualZeroSlice_physicalBase_area_assembly_of_zeroFibre_restrictions`
accepts only

```text
allocatedPiece i ∩ data.zeroFibre
  = actualZeroSlice (x i) '' tangentCell i
```

and derives the canonical physical-base equality internally.  The
`...of_common_normalRank` specialization removes the manually supplied
common Hausdorff dimension under an explicit common normal-rank hypothesis.
This is the correct semantic bridge from local actual-slice images to a
countable Hausdorff/normal-Gram sum.

The exact identity
`canonicalOwnedPhysicalBase(piece) = piece ∩ data.zeroFibre` is checked in
`P2NSRSAllocatedPieceZeroFibreRestriction.lean`; the companion declaration
`exists_countable_actualZeroSlice_physicalBase_area_assembly_of_base_images`
feeds physical-base image certificates into the same countable sum.  The
obstruction module independently checks that an ambient piece with a
nonzero-normal point cannot equal an actual zero-slice image.

## Exact remaining blocker

No current NSR-S hypothesis proves the required image realization for a
generic allocated piece or its zero-fibre restriction.  In particular, the
ambient allocated rectangle generally contains nonzero-normal points, so the
identity `allocatedPiece = actualZeroSlice '' T` is false in the existing
countermodel.  The valid target is the restricted identity above, but it
still needs a derived fixed-source Euclidean/topological chart window that
contains the selected Borel zero-fibre restriction.  Germ equality of the
Euclidean inverse and topological chart inverse alone does not provide this
containment or a common Borel domain.

Thus the bridge is complete **conditional on the displayed restrictions**;
G2-1 remains `in_progress` until that geometric containment/image lemma is
proved.  No coarea theorem, physical mass estimate, or parent-gate result is
asserted here.

The newly registered `P2N1FixedSliceTangentCellAtom.lean` closes the elementary
domain-side premise that each positive-radius closed tangent cell is compact,
Borel, and nonempty.  It does not supply the missing physical image
realization, so the G2-1 status is unchanged.
