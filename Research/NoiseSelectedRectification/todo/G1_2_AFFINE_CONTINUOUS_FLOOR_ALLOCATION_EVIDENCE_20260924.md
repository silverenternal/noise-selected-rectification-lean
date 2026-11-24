# G1-2 affine continuous floor-allocation evidence — 2026-09-24

## Atomic producer/consumer claim

`G1_2AffineSheetContinuousFloorAllocation20260924.lean` proves, for every
fixed reciprocal-grid parameter `q`, existence of a countable
`ContinuousFloorRefinedAnchoredSliceAllocation` for the concrete affine
sheet.  Every returned tangent cell has a checked

```lean
ContinuousOn (actualZeroSlice ... center_i) tangentCell_i
```

and the theorem retains the prior producer's positive `c i`, open floor
`floorDomain i`, pointwise intrinsic `G_q` lower bound, and normal-Gram
Hausdorff reassembly identity.

## Why the continuity is compatible

This is not an intersection of an already-selected allocation with an
unrelated continuity ball.  The fixed-source producer
`exists_owned_common_window_tangentBall_borel_pullback_area` first takes the
minimum of its area radius and its Bochner continuity radius, then forms the
selected Borel pullback cell under that common cap.  The local-section and
ambient-ball producers thread the resulting `ContinuousOn` field through to
`exists_parameterized_actualSlice_zeroFibre_area_assembly`; the affine module
packages that exact field.

## Checked scope

The result gives a usable input to
`ContinuousFloorRefinedAnchoredSliceAllocation.tangent_inter_preimage_measurable`.
It does **not** select a canonical allocated child, establish an
anchored-to-canonical bridge, prove canonical nonescape or dimensions, or
identify any raw density/charge with a canonical one.

## Replay

```text
lake env lean Research/NoiseSelectedRectification/G1_2AffineSheetContinuousFloorAllocation20260924.lean
```

completed with only `propext`, `Classical.choice`, and `Quot.sound` in the
printed theorem axiom report.
