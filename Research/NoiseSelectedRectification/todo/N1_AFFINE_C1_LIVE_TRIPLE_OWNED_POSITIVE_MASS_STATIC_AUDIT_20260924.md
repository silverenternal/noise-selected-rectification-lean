# Refined C1/live triple owned positivity — static audit (2026-09-24)

Second-stage N1/G2 only.

The refined family is literally compatible with the generic positivity
closure:

- ownership is `pairOwnedC1Cell` on
  `affineC1LiveCoreTubePairCandidate`;
- the first nonempty candidate is retained without reindexing;
- `activeAffineC1LiveCoreTubeCOVData_cell_eq_candidate` identifies that
  candidate with the same refined live-COV view cell;
- the active branch of `affineC1LiveCoreTubeTotalCOVData` retains that view;
- `correctedExplicitCellMeasure_ae_mem_cell` removes the redundant
  restriction to the full owned cell;
- `affineAlignedNormalTube_correctedExplicitCellMeasure_univ_pos` supplies
  strict mass positivity.

The concrete theorem supplying the old existential premise is
`exists_positive_affineC1LiveCoreTubeOwnedCorrectedRestriction`.  The final
wrapper `affineC1LiveCoreTube_ownedRestriction_global_COV_without_hpos`
therefore has no existential `hpos` argument.

## Focused replay

Root replayed

```text
lake env lean Research/NoiseSelectedRectification/N1AffineC1LiveTripleOwnedPositiveMassClosure20260924.lean
```

on 2026-09-24 after building its two registered imports.  The command exited
successfully.  The three printed declarations depend only on `propext`,
`Classical.choice`, and `Quot.sound`; no `sorryAx` remains.  Status:
`focused_replay_passed`, pending the aggregate registered replay.
