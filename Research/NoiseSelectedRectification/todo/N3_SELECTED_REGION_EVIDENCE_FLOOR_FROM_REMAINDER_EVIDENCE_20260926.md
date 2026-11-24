# N3 selected-region evidence floor from vanishing remainder (2026-09-26)

`N3SelectedRegionEvidenceFloorFromRemainder20260926.lean` verifies the generic
measure-theoretic adapter
`eventually_setIntegral_floor_of_full_floor_and_remainder`.

Given a measurable selected set `A`, integrable nonnegative densities, a full
set floor `c * ε^q ≤ ∫ f ε`, and a vanishing complementary rescaled integral,
it proves the selected set floor
`(c/2) * ε^q ≤ ∫_A f ε` eventually.  The proof uses `integral_add_compl`,
positivity of `ε^q` on `𝓝[>] 0`, and an eventual `c/2` bound from the remainder
limit.

Validation:

```text
lake env lean Research/NoiseSelectedRectification/N3SelectedRegionEvidenceFloorFromRemainder20260926.lean
```

The declaration has trusted dependencies only `propext`, `Classical.choice`,
and `Quot.sound`.

This is an analytic adapter only. It does not supply the physical-cell image,
cellwise ratio limit, or any allocation geometry.
