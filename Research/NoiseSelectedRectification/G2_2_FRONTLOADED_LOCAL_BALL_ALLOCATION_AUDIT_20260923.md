# G2-2 front-loaded local-ball allocation audit (2026-09-23)

## Certified result

`G2_2FrontloadedLocalBallAllocation20260923.lean` proves a separate,
anchor-dependent allocation construction.  Given a zero-fibre anchor `x`, it
places the open canonical source selected at `x`, intersected with the open
residual near-level domain, at index zero.  The rest of a countable canonical
source cover is placed after it and then least-index disjointified.

The checked theorem
`exists_nsrs_frontloaded_local_source_allocation` establishes:

1. Borel, pairwise-disjoint allocated cells;
2. coverage of the same residual near-level set;
3. containment of every allocated cell in the canonical physical region; and
4. the zeroth allocated cell is an ambient neighbourhood of the chosen `x`.

The generic theorem
`positive_measure_frontloaded_zero_of_positive_subslice` proves that any
positive measure carried by a local sub-slice of that zeroth cell remains
positive after allocation.  It is directly usable with a previously supplied
weighted Hausdorff/slice measure certificate.

Focused verification from the lake root:

```sh
lake env lean Research/NoiseSelectedRectification/G2_2FrontloadedLocalBallAllocation20260923.lean
```

succeeds.  The three printed axiom reports contain only Lean's standard
`propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` or new axiom is
introduced.

## Exact scope and remaining bridge

This allocation depends on the selected anchor.  It is therefore **not**
definitionally the fixed `nearLevelCanonicalAllocatedCell` family used by the
existing canonical tail and `sliceCharge` series.  The theorem proves local
partition geometry and local charge retention only.

To use it in the G2-2 global tail proof, one still needs a reassembly theorem
that either:

- replaces the canonical tail series by this anchor-dependent allocation while
  preserving its finite-head/tail accounting, or
- compares the locally retained charge with a canonical disjoint charge using
  a bounded-overlap, trace, or partition-of-unity estimate.

The first cell deliberately takes priority over every later source.  This
solves interior retention at one selected anchor, but it cannot simultaneously
give all overlapping anchors an interior-owning disjoint cell.  No such global
claim is made here.
