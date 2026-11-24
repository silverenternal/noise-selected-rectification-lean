# G1-2 allocated directional area formula evidence (2026-09-19)

## Status

`passed` as a conditional, kernel-checked composition atom; G1-2 remains
`in_progress`.

## Artifact

`G1_2AllocatedDirectionalAreaFormula20260919.lean`

Declaration:

`VPSP.G1_2AllocatedDirectionalAreaFormula20260919.exists_allocated_zero_fibre_restriction_area_formula`

## Checked content

For a fixed owner stratum and allocated rectangle index, the theorem supplies
a positive radius (the minimum of the local physical-base area radius and the
independent zero-fibre image radius). For every measurable tangent cell in
that radius, if the two directional certificates hold,

1. the allocated piece's zero-fibre restriction is contained in the actual
   zero-slice image;
2. the actual zero-slice image is contained in the allocated piece;

then the canonical owned physical base of the allocated piece equals that
actual image, and its Hausdorff measure equals the checked normal-Gram
integral over the tangent cell.

The proof composes:

- `canonicalOwnedPhysicalBase_nearLevelAllocatedRectanglePiece_eq_zeroFibre_restriction`;
- `nearLevelAllocatedRectanglePiece_inter_zeroFibre_eq_actualZeroSlice_image`;
- `exists_owned_actualZeroSlice_physicalBase_area_formula`.

The minimum radius is explicit because the area formula and fibre-purity
certificate are obtained from separate local witnesses. No ambient allocated
rectangle is identified with a slice image, and no global allocation cover or
coarea theorem is inferred.

## Verification

```text
lake build Research.NoiseSelectedRectification.G1_2AllocatedDirectionalAreaFormula20260919
lake env lean Research/NoiseSelectedRectification/G1_2AllocatedDirectionalAreaFormula20260919.lean
```

Both complete successfully; the declaration's `#print axioms` output contains
only the standard Lean foundations used by the imported checked modules.
