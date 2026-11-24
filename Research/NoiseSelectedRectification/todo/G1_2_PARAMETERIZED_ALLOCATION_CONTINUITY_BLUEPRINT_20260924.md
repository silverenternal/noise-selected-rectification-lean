# G1-2 parameterized allocation continuity blueprint — 2026-09-24

## Audited construction

`P2NSRSParameterizedCommonWindowAreaAssembly20260923.exists_parameterized_actualSlice_zeroFibre_area_assembly`
selects, for every zero-fibre centre, the local result
`exists_owned_ambient_ball_restricted_local_section_graph_area`.  It retains
only the Borel tangent cell, its image equality, image containment in the
caller window, and the area identity.

The local selected cell does internally have a bound

```lean
cell i ⊆ closedBall p0.snd (min (r i / 2) (s i))
```

(the `hcellbound` result in lines 96–99 of the parameterized assembly), but
that bound and the radii are erased from its public conclusion.

## Existing continuity source

`P2ActualBochnerSliceArea.exists_actualSlice_continuous_density_closedBall`
proves for each owned stratum centre a positive `rC` and

```lean
ContinuousOn (actualZeroSlice data hclean x) (closedBall p0.snd rC).
```

This is a separate existential witness.  It cannot be combined by logic alone
with the area constructor's independently selected `min (r/2) s`: neither
radius is ordered against the other in the exported API.  Hence the current
public parameterized allocation does not prove `ContinuousOn` on its returned
cells.

## Checked minimal consumer API

`G1_2AnchoredSliceAllocationContinuity20260924.lean` defines
`ContinuousFloorRefinedAnchoredSliceAllocation`, retaining exactly
`continuousOn_actualZeroSlice` on every returned tangent cell.  Its checked
constructor packages an existing floor-refined allocation if it exports:

1. a positive per-child radius;
2. containment of its tangent cell in the corresponding closed ball; and
3. continuity of `actualZeroSlice` on that same ball.

The module's `tangent_inter_preimage_measurable` then discharges the Borel
preimage step for any Borel target, including canonical pieces.  It contains
no canonical allocation or bridge assertion.

## Minimal producer patch

A genuine strengthened parameterized producer must preserve compatible local
witnesses, rather than attach an unrelated continuity radius after the fact.
The narrowest correct route is a new variant of
`exists_owned_common_window_tangentBall_borel_pullback_area` in
`P2NSRSFixedSourceTangentBallBorelArea.lean`:

- obtain its area radius `sA` and the Bochner continuity radius `sC`;
- set the local tangent cap to `min sA sC` before forming the selected Borel
  pullback cell;
- retain both `cell ⊆ closedBall p0.snd (min (r/2) (min sA sC))` and the
  restricted `ContinuousOn actualZeroSlice` certificate;
- thread these fields through the ambient-ball restricted theorem and then
  the parameterized disjointification theorem.

Only after that producer exists can
`G1_2AffineSheetParameterizedFloorAllocation20260923` instantiate the
continuous allocation interface.  The present allocation must not be silently
coerced into it.
