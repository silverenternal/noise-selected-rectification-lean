# N3 whole promoted-region geometry and floor package (2026-09-26)

## Verified artifact

`N3WholePromotedRegionFloorPackage20260926.lean` compiles with:

```text
lake env lean Research/NoiseSelectedRectification/N3WholePromotedRegionFloorPackage20260926.lean
```

The theorem
`N3WholePromotedRegionFloorPackage20260926.wholePromotedRegion_geometry_and_floor`
packages three facts for the complete promoted allocation:

1. the selected set is definitionally its own physical-cell image;
2. its global complement is contained in the certified residual near-level
   Gaussian-gap complement;
3. a positive rescaled limit on any one allocated cell yields the eventual
   full-evidence floor `(L / 2) * epsilon^q ≤ energyGapEvidence ...`.

The trusted declaration boundary reports only `propext`, `Classical.choice`,
and `Quot.sound`; no `sorry` or new axiom is introduced.

## Scope boundary

This closes the `hImage`/`hGap` and positive-evidence-floor obligations for the
**whole promoted region**. It does not identify an individual allocated cell
with that region: the complement of one cell still contains all other cells.
It also does not prove a cellwise small-noise ratio limit. Such a limit remains
a caller obligation for N3 BL assembly.
