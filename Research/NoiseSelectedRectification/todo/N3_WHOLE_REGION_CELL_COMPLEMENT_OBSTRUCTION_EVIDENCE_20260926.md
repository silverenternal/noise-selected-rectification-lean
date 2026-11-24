# N3 whole-region versus cellwise complement obstruction (2026-09-26)

Module: `N3WholeRegionCellComplementObstruction20260926.lean`

The theorem `whole_union_complement_empty_individual_complement_nonempty`
constructs two cells on `Bool` whose union has empty whole-space complement,
while the complement of the first cell is nonempty. Thus a remainder estimate
for the complement of the whole promoted region cannot be reused as a
per-cell remainder/gap estimate without cross-cell exclusion or a
cell-specific decomposition.

Focused verification:

```text
lake env lean Research/NoiseSelectedRectification/N3WholeRegionCellComplementObstruction20260926.lean
```
