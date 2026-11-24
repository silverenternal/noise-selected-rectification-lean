# G1-2 measurable physical allocation boundary

Date: 2026-09-15

Status: **the smallest already-derived physical allocation is a Borel,
pairwise-disjoint reassembly of the near-level region; it does not derive
normal-section control.** A new kernel-checked finite obstruction records why
the stronger conclusion cannot be inferred from least-index
disjointification.

Historical-status clarification (2026-09-19): the FrozenGram theorem names
appearing below are archival references only; that file is currently
unregistered because its transitive declarations reach `sorryAx`.  The
trusted replacement is the registered owner-incidence interface.

## Derived NSR-S allocation and exact scope

The existing chain provides a genuine measurable physical construction:

1. `P2NSRSNearLevelPhysicalAllocation.exists_enumerated_disjoint_nearLevelCanonicalAllocation`
   derives countably many open canonical sources `U_n`, with Borel cells
   `disjointifyCover U n`, pairwise disjointness, and
   `residualNearLevelSet subset ⋃ n, disjointifyCover U n`.
2. `P2NSRSNearLevelPhysicalAllocation.measurableSet_nearLevelCanonicalAllocatedCell`,
   `pairwiseDisjoint_nearLevelCanonicalAllocatedCell`, and
   `residualNearLevelSet_subset_nearLevelCanonicalAllocatedRegion` expose
   that result at the selected NSR-S allocation.
3. `P2NSRSCountableOwnershipCover.iUnion_disjointifyCover_eq` gives exact
   reassembly of the union of the selected open sources.  Thus the allocation
   neither loses nor duplicates any point of that union.
4. On the literal zero fibre,
   `P2NSRSNearLevelFrozenGramInterface.zeroFibre_eq_iUnion_nearLevelCanonicalAllocatedStratumSlice`
   and
   `pairwiseDisjoint_nearLevelCanonicalAllocatedStratumSlice` give a Borel,
   single-use slice partition.  The finite slice-head refinement then has an
   exact intrinsic-measure sum in
   `P2NSRSFiniteAllocatedSliceRectangleRefinement.intrinsicMeasure_allocatedStratumHead_eq_sum_rectangleSlicePiece`.

These are the minimal physical Borel coverage/reassembly facts derivable from
the current NSR-S hypotheses.  They do **not** say that an allocated ambient
cell is a product set, that it is saturated along a normal coordinate, or that
its normal sections lie over its own literal zero trace.

## Kernel-checked finite obstruction

`P2FiniteLeastIndexAllocationObstruction.lean` defines, in `R x R`,

```text
U0 = (-2,2) x (-1,1)
U1 = (-1,1) x (-3,3)
D1 = U1 \ U0
Z  = R x {0}.
```

The Lean declarations prove:

* `D1_inter_zeroFibre_eq_empty`: `D1 intersect Z = empty`;
* `upper_rectangle_subset_D1`: `(-1,1) x (1,2) subset D1`;
* `volume_upper_rectangle_pos`; and
* `volume_D1_pos`.

Hence a least-index cell can have strictly positive planar volume while its
own zero trace is empty.  In particular, none of the following can be a
consequence of Borelness, disjointness, source containment, and exact union
reassembly alone:

```text
allocated cell is normal-saturated over (allocated cell intersect Z)
every normal section of an allocated cell lies over its own zero trace
ambient mass of each allocated cell is controlled by its own slice charge.
```

This is a set-theoretic countermodel for a proposed generic bridge.  It does
not claim that every NSR-S instance realizes these two rectangles, and it does
not weaken the valid allocation or slice-reassembly results above.

## Relation to the chart-transition atom

`P2NSRSEuclideanChartTransition.euclideanRankSelectedChartTransition_inverse_apply`
proves that coordinates on an actual overlap describe the same ambient point.
It supplies neither a common normal bundle coordinate nor preservation of
normal rays across the overlap.  Therefore chart-transition compatibility
cannot repair the finite obstruction: the loss of saturation occurs when the
ambient sources are disjointified.

## Admissible next atom

No premise-wrapper was added.  The genuinely missing derived object remains a
normal-window/base partition whose physical pieces have section control and
whose reassembly is exact or controlled a.e.  Once derived from the current
local charts, it can instantiate the already kernel-checked
`P2ProductSectionDomination.lintegral_sectionControlled_le_productEnvelope`.
Adding that witness as a new NSR-S hypothesis would only restate G1-2/G2-2.

The new finite obstruction is an admissible kernel-checked atom because it
proves a concrete falsification boundary without adding any premise or
changing a parent theorem.

## Reproduction

From the repository root:

```sh
lake env lean Research/NoiseSelectedRectification/P2FiniteLeastIndexAllocationObstruction.lean
lake env lean scripts/NSRTrustedBoundary.lean
```

The focused declaration replay prints only `propext`, `Classical.choice`, and
`Quot.sound`.  This closes no G1-2/G2-2 gate; both remain `in_progress` on the
derived redistribution and relative physical/Hausdorff bridge.
