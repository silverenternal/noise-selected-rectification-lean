# N1 affine pair core corrected-cell bridge (2026-09-26)

Implemented `N1AffinePairCoreCorrectedCellBridge20260926.lean` and registered it in `lakefile.lean`.

The module proves three literal handoff facts for every typed pair tube `P`:

- `pairTube_cell_eq_correctedCOVCell`: the pair tube's physical square is definitionally the same set as the child-independent corrected COV view's `cell`;
- `pairTube_correctedMeasure_ae_mem_cell`: the corrected explicit physical measure is almost-everywhere supported on that same pair cell;
- `pairTube_restrict_correctedPhysicalSubset_eq_preimage`: restriction to a selected product subset agrees with restriction to its literal physical preimage.

Focused replay:

```text
lake env lean Research/NoiseSelectedRectification/N1AffinePairCoreCorrectedCellBridge20260926.lean
```

passed with the standard trusted axioms (`propext`, `Classical.choice`, `Quot.sound`). This bridge does not claim that a full positive-radius tube is contained in the relative-interior core; that remains a separate geometric premise.
