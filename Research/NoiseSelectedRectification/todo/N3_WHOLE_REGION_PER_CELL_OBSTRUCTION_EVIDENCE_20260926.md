# N3 whole-region versus per-cell obstruction evidence (2026-09-26)

`N3WholeRegionPerCellObstruction20260926.lean` proves
`whole_region_remainder_does_not_imply_cell_remainder_empty`.  The explicit
finite model uses `region = Set.univ` on `Bool`, two disjoint cells
`{false}` and `{true}`, and `cemetery = regionᶜ`.  Thus the whole-region
remainder is empty while `region \ {false}` is nonempty.  This formally
separates a promoted whole-region complement estimate from the fixed-cell
complement/gap estimate required by N3.

The module was previously omitted from the lake/trusted-boundary registration;
it is now registered in both.  The proof was repaired so that focused Lean
checking reports only the trusted axioms `propext`, `Classical.choice`, and
`Quot.sound`; it has no `sorryAx`.  This is an obstruction/countermodel, not a
small-noise limit or a physical posterior theorem.

Validation:

```text
lake env lean Research/NoiseSelectedRectification/N3WholeRegionPerCellObstruction20260926.lean
```

