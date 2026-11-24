# G2-2 affine selected-source choice obstruction: evidence

## Lean artifact

`Research/NoiseSelectedRectification/G2_2AffineSelectedSourceChoiceObstruction20260924.lean`

Main checked declarations:

- `identityGlobal_coe_eq_identityUnit`
- `zero_mem_both_identity_sources`
- `identity_sources_ne`
- `strictIFT_source_eq_chosen`
- `rankSelectedOrthogonalProductChart_proof_irrel`
- `affineExplicitGlobalChart_source`
- `affineSheet_explicitPhysicalTube_nonescape`
- `hasAffineExplicitNearLevelNonescape`

## Focused replay

Command:

```text
lake env lean Research/NoiseSelectedRectification/G2_2AffineSelectedSourceChoiceObstruction20260924.lean
```

Result on 2026-09-24: passed.  The printed declarations use only:

```text
propext
Classical.choice
Quot.sound
```

There is no `sorryAx`.

## Status

The source-transport premise is precisely obstructed at the selected-open-set
API boundary.  The explicit affine replacement is proved and replayed, but
is intentionally not promoted as the old canonical region.

