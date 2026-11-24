# N3 finite-head ratio/cemetery bridge (2026-09-26)

Module: `N3FiniteHeadRatioCemeteryBridge20260926.lean`

The theorem `tendsto_ratio_of_finite_head_with_dominated_cemetery_numerator`
feeds a cemetery numerator into the existing finite-head ratio assembly. An
omitted observable tending to zero and eventual bounds
`0 ≤ cemeteryNum ≤ omitted` imply the cemetery numerator tends to zero by
`squeeze_zero'`; the finite-head decomposition identities, all cellwise limits,
denominator limit, and nonzero denominator are retained as explicit caller
hypotheses. No physical allocation/image transport is inferred.

Focused verification:

```text
lake env lean Research/NoiseSelectedRectification/N3FiniteHeadRatioCemeteryBridge20260926.lean
```
