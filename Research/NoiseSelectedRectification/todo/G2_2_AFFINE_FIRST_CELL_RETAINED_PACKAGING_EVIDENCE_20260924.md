# G2-2 affine first-cell retained packaging evidence (2026-09-24)

## Artifacts

- Blueprint:
  `todo/G2_2_AFFINE_FIRST_CELL_RETAINED_PACKAGING_BLUEPRINT_20260924.md`
- Lean proof:
  `G2_2AffineFirstCellRetainedPackaging20260924.lean`
- Semantic audit:
  `todo/G2_2_AFFINE_FIRST_CELL_RETAINED_PACKAGING_AUDIT_20260924.md`

## Kernel-checked declarations

`exists_parameterized_actualSlice_zeroFibre_area_assembly_firstCell` replays
the parameterized area/reassembly constructor and additionally returns the
derived facts

```text
IsOpen (B 0)
centers 0 ∈ B 0.
```

`exists_affineFirstCellRetainedAllocation` instantiates that theorem with the
real affine intrinsic-density floor family and returns a concrete
`ContinuousFloorRefinedAnchoredSliceAllocation` retaining:

- its positive floor constants and lower bounds;
- its exact Hausdorff reassembly identity;
- label-zero openness and centre membership;
- one positive radius at the same label-zero centre;
- selected-chart target containment and literal inverse agreement on the
  corresponding full-coordinate closed ball;
- the exact `volume = H¹(actualZeroSlice '' s)` formula for every measurable
  subcell of the tangent closed ball at that same radius.

## Replay

Run from the repository root:

```sh
lake env lean \
  Research/NoiseSelectedRectification/G2_2AffineFirstCellRetainedPackaging20260924.lean
```

Observed result: exit code `0`.

The two printed declarations depend only on:

```text
propext
Classical.choice
Quot.sound
```

No `sorryAx` is present.  Registration and global replay are intentionally
left to the integration owner.

## Status

`passed_scoped`, pending registration.  General-label neighbourhood
retention and same-canonical-child incidence remain open.
