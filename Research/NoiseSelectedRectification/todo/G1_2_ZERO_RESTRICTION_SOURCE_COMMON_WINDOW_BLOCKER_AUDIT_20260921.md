# G1-2 zero-fibre restriction: source/common-window incompatibility audit (2026-09-21)

**Disposition:** exact blocker audit; no new general image theorem is
registered.  The existing zero-fibre restriction and owner-incidence results
remain valid.  G1-2 and G2-1 remain `in_progress`.

## What the checked allocation proves

For a rectangle family `rectangle` and index `i`, the promoted ambient
piece is

```text
nearLevelCanonicalAllocatedRegion ∩ disjointifyCover rectangle i.
```

Its physical part has the exact checked identities

```text
nearLevelAllocatedRectanglePiece ... rectangle i ∩ zeroFibre
  = disjointifyCover rectangle i ∩ zeroFibre
  = ⋃ k, rectangleOwnerIncidenceCell ... rectangle i k.
```

The second equality is
`G1_2RectangleOwnerIncidenceRefinement20260918.
allocatedRectanglePiece_inter_zeroFibre_eq_iUnion_rectangleOwnerIncidenceCell`.
For every `k`, the corresponding allocated cell lies in the reciprocal-grid
owned COV source at its selected owner base, and the zero-fibre restriction
lies in that owner's literal stratum.  These are genuine useful
restriction-level facts; none identifies an entire ambient piece with a zero
slice.

## The missing implication

Fix one owner source (x).  Two independently derived positive radii occur.

* The reciprocal-grid COV radius gives an open physical source
  `localCOVCellSource x r_cov`.  It is contained in the source of the
  rank-selected topological chart and recognizes the stratum on its zero
  fibre.
* `exists_owned_common_euclidean_topological_zeroSlice_window` gives a
  separate (r_win>0), on whose Euclidean coordinate window the strict
  Euclidean local inverse defining `actualZeroSlice` agrees with the
  topological chart inverse.

The current API proves neither

```text
localCOVCellSource x r_cov ⊆ commonWindow x r_win
```

nor an equivalent statement saying that all zero-fibre points of the chosen
COV source have a common-window coordinate with frozen normal component.
Both radii are positive, but positivity alone supplies no inclusion between
the two independently selected balls.  The COV certificate only controls the
rank-selected chart source; the actual-slice equality is a *germ* statement
until the separate common window is imposed.

Consequently, the available implications stop at

```text
rectangleOwnerIncidenceCell i k
  ⊆ reciprocalGridCOVSource(ownerBase k) ∩ ownerStratum,
```

whereas the forward image witness needed by the local area bridge is

```text
rectangleOwnerIncidenceCell i k
  ⊆ actualZeroSlice(ownerBase k) '' tangentCell.
```

The latter does not follow from source membership plus stratum recognition
without the common-window coordinate/reconstruction theorem.  The rectangle
disjointification cannot repair this: it only makes rectangle membership
disjoint and a single rectangle piece can contain contributions from
arbitrarily many allocation-source indices (k).

## Required replacement route

A sound replacement must introduce a refined *source/window* family before
claiming slice realization.  For each source base it needs:

1. a positive radius below both the reciprocal-grid COV radius and a
   common-window radius;
2. a source subset (or open subsource) contained in that common window;
3. a theorem reconstructing every zero-fibre point of that subset as
   `actualZeroSlice x t`, with its frozen-normal coordinate and a Borel
   tangent pullback;
4. a countable-selection/disjointification theorem for this **refined**
   family, proving that its union still covers the literal zero fibre.

Items 1--3 are local geometry work.  Item 4 is essential: shrinking the
already selected near-level allocation cells after their disjointification
does not preserve the existing zero-fibre cover automatically.  Although the
raw family centered at every literal fibre point suggests a future
Lindelöf-based construction, no checked theorem currently creates the
source/common-window refined cover or proves its countable selected union
covers `zeroFibre`.

Only after that coverage theorem can the existing
`P2NSRSCountableVariableActualZeroSliceAreaAssembly` consume the per-cell
slice identities.  This audit therefore records a concrete missing theorem
rather than converting an unproved local containment into an assumption
hidden inside an allegedly general allocation result.

## Focused replay

```sh
lake env lean Research/NoiseSelectedRectification/G1_2RectangleOwnerIncidenceRefinement20260918.lean
lake env lean Research/NoiseSelectedRectification/G1_2NormalWindowOwnerCellBridge20260918.lean
lake env lean Research/NoiseSelectedRectification/G1_2FixedSourceLocalActualSection20260921.lean
```

All three commands completed on 2026-09-21.  Their printed declarations use
only `propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` was
reported.

