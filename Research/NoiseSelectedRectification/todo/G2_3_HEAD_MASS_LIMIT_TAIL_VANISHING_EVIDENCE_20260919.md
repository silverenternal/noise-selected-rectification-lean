# G2-3 head-mass limit implies tail-mass vanishing (2026-09-19)

`G2_3HeadMassLimitTailVanishing20260919.lean` proves the sequential
normalization atom
`VPSP.G2_3HeadMassLimitTailVanishing20260919.tendsto_canonical_tail_mass_zero_of_head_mass_tendsto_one`.

For a finite probability measure `law`, a sequence of finite measures `head n`
with `head n ≤ law` has canonical tails `law - head n`.  If
`head n univ → 1`, the checked identity

```text
(law - head n) univ = 1 - (head n) univ
```

and continuity of finite `ENNReal` subtraction give
`(law - head n) univ → 0`.  The theorem is an explicit sequence-level
consequence of domination and normalization; it does not prove either
hypothesis for a general NSR-S posterior head, and therefore leaves the G2-3
parent gate `in_progress`.

Focused validation:

```text
lake build Research.NoiseSelectedRectification.G2_3HeadMassLimitTailVanishing20260919
lake env lean Research/NoiseSelectedRectification/G2_3HeadMassLimitTailVanishing20260919.lean
```
