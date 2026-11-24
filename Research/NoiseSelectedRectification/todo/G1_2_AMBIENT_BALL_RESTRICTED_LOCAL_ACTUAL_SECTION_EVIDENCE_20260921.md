# G1-2 ambient-ball Borel-restriction local-section evidence — 2026-09-21

## Checked artifact

`G1_2AmbientBallRestrictedLocalActualSection20260921.lean` proves
`exists_owned_ambient_ball_restricted_local_section_graph_area`.
For an owned clean-stratum centre it obtains positive `r`, `s`, and `ε`.
Writing `B0 = Metric.ball x ε ∩ data.zeroFibre`, every Borel `B' ⊆ B0` has a
measurable frozen-normal tangent cell.  Its `actualZeroSlice` image equals
`B'` by the two directed graph relations, stays in the stated tangent and
coordinate balls, and satisfies the normal-Gram Hausdorff-area identity.

## Focused verification

```text
lake env lean Research/NoiseSelectedRectification/G1_2AmbientBallRestrictedLocalActualSection20260921.lean
```

passed.  The printed theorem dependency boundary contains only `propext`,
`Classical.choice`, and `Quot.sound`.

## Exact global boundary

`G1_2AmbientRefinedAllocationActualSlice20260921.lean` supplies Borel cells
of the form `disjointifyCover U n ∩ zeroFibre`, and each lies in its selected
ambient-ball parent.  The present atom can therefore supply the missing
*local* Borel two-sided image and area certificate once that parent containment
is threaded through the witness choice.

This does **not** feed the existing
`G2_1CountableLocalSectionCertificateComposition20260921` directly.  Its
input is the old `nearLevelAllocatedRectanglePiece ... rectangle n`, while the
refined cells come from a distinct ambient allocation and no theorem identifies
the two allocations or their canonical physical bases.  A separate countable
physical-base measure/area assembly for the refined allocation is still
required.  G1-2 and G2-1 remain `in_progress`; no general NSR-S coarea,
area, or allocation conclusion is claimed.
