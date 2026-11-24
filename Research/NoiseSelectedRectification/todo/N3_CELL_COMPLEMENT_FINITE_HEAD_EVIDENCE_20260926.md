# N3 finite-head and cemetery-only cell complement evidence (2026-09-26)

`N3CellComplementFiniteHead20260926.lean` adds two exact refinements of the
literal cell decomposition.

* `compl_cell_eq_cemetery_union_finset_cross_cells` replaces the countable
  cross-cell union by a finite `Finset` union when the caller explicitly
  supplies a finite support containing every nonempty cross-cell piece.
* `compl_cell_eq_cemetery_of_all_other_cells_empty` proves the cemetery-only
  special case when every cell other than the selected index is empty.

Neither result derives finite support, cell exclusion, physical image
identification, or a small-noise estimate.  Those remain caller obligations;
the hypotheses are deliberately explicit so this middleware cannot be read as
a generic cross-cell tail theorem.

Validation:

```text
lake env lean Research/NoiseSelectedRectification/N3CellComplementFiniteHead20260926.lean
```

passed.  The declarations report only the standard logical axioms
`propext`, `Classical.choice`, and `Quot.sound`.  The module is registered in
`lakefile.lean`.
