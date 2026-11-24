# G2-1 fixed-source zero-fibre restriction chart-realization blocker

Date: 2026-09-15

Status: **blocked at a named geometric containment lemma.**  This note adds
no theorem, no premise wrapper, no gate promotion, and no execution-ledger
entry.

## Intended atom

For a fixed canonical COV source based at `x`, a Borel set `B` in the
literal zero fibre and in that source should be pulled back to a Borel tangent
set `T_B` in the actual zero-slice radius, with

```text
B = actualZeroSlice data hclean x '' T_B
```

and then the already checked fixed-slice Hausdorff/normal-Gram formula should
be applied to `T_B`.

## Replayed local interfaces

The following existing results compile and were inspected:

```sh
lake env lean Research/NoiseSelectedRectification/P2ActualTangentSliceArea.lean
lake env lean Research/NoiseSelectedRectification/P2NSRSActualZeroSlicePhysicalBaseArea.lean
lake env lean Research/NoiseSelectedRectification/P2NSRSAllocatedPieceZeroFibreRestriction.lean
lake env lean Research/NoiseSelectedRectification/P2NSRSLocalCOVCell.lean
```

They provide the following separate facts.

1. `P2NSRSActualZeroSlicePhysicalBaseArea.
   exists_owned_actualZeroSlice_physicalBase_area_formula` gives a positive
   tangent radius and the exact Hausdorff/normal-Gram identity for measurable
   tangent cells already contained in that ball.
2. `P2NSRSLocalCOVCell.
   localCOVCellChart_restrict_measurableEmbedding_of_source_subset` gives a
   measurable embedding for the **topological local COV chart** restricted to
   its named source.
3. `P2NSRSEuclideanProductCoordinate.
   eventuallyEq_euclideanLocalInverse_euclideanChart_symm` identifies the
   Euclidean local inverse used by `actualZeroSlice` with the topological
   chart inverse only as a germ at the selected coordinate.  Its own
   documentation explicitly states that selection of a common compact owned
   COV domain is still a later bridge.

## Missing containment

No available theorem establishes the required implication

```text
z ∈ canonicalOwnedCellSource data hclean howner alpha x
z ∈ data.zeroFibre
-----------------------------------------------
z ∈ actualZeroSlice data hclean x '' closedBall p0.snd r
```

for the positive radius `r` returned by the actual-slice area theorem, or for
any derived common subdomain.  The source-side measurable embedding cannot
supply this: it parametrizes the topological chart, while the requested image
is produced by the Euclidean local inverse.  Germ equality permits a smaller
neighbourhood around the base point, but the current API supplies neither a
named neighbourhood contained in both domains nor a theorem transporting an
arbitrary Borel zero-fibre restriction of the canonical source into it.

Consequently defining `T_B` as an inverse/preimage would make the desired
image equality conditional on precisely the unproved containment.  Adding
that equality as a hypothesis would only conceal the missing geometric
lemma, so no Lean module has been added.

## Exact next lemma

The next admissible theorem is a **common owned Euclidean/topological COV
window** lemma.  It must derive, from the fixed source data, a positive radius
(or another explicit Borel coordinate window) on which:

1. the Euclidean local inverse and topological chart inverse agree;
2. the corresponding zero-normal slice has image equal to the literal
   zero-fibre restriction of that window; and
3. the restriction is Borel/measurably embedded.

Only after that lemma can a Borel `B` contained in this *derived* window be
pulled back and transported by the fixed-slice area formula.

## Non-claims

This blocker does not refute a local chart realization after such a common
window is derived.  It does not affect the checked exact zero-fibre
restriction identity, canonical slice-charge accounting, or the conditional
countable area assembly.  It proves no coarea theorem, physical mass bound,
or global posterior conclusion.
