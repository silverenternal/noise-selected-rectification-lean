# N2 physical Spec compactness obstruction (2026-09-26)

`N2PhysicalSpecCompactnessObstruction20260926.lean` constructs a valid
`P2NSRSPhysicalMajorant.Spec` on `X = ℝ` with one index (`Unit`), zero
measure, `P.cell () = Set.univ`, zero likelihood and majorant, and constant
positive normalizer.  All Spec fields (measurability, coverage,
disjointness, domination, summability, and cell bound) are discharged in
Lean.  It then proves `¬ IsCompact (P.cell ())`, since the real line is not
compact.

This countermodel establishes that the generic Spec interface cannot imply
compactness of allocation cells. Therefore
`exists_finset_uniform_normalized_tail_lt_and_compact_head` must retain
`∀ i, IsCompact (P.cell i)` as a caller premise. It does not claim that the
actual promoted NSR allocation cells are noncompact.

Verification:

```sh
lake env lean Research/NoiseSelectedRectification/N2PhysicalSpecCompactnessObstruction20260926.lean
```

passes with only standard Lean foundation axioms and no `sorryAx`.
