# N3 signed-denominator absolute ratio bound evidence (2026-09-26)

`N3RatioSignedAbsoluteBound20260926.lean` proves
`eventually_abs_div_le_of_tendsto_ne_zero`: for real functions `num`, `den`
with limits `N`, `D` and `D ≠ 0`, the absolute quotient is eventually bounded by
`(|N|+1)/(|D|/2)`.  Applying `Tendsto.abs` to the denominator gives a strict
half-limit floor for `|den|`, so the result also covers signed intermediate
normalizers.  It is a strict extension of the positive-denominator adapter,
while physical denominators remain handled by the positive gate.

This is analytic ratio middleware only.  It assumes both limits and does not
identify cells, tails, images, coarea, or a generic NSR-S posterior.

Focused check:

```text
lake env lean Research/NoiseSelectedRectification/N3RatioSignedAbsoluteBound20260926.lean
```

Trusted dependencies are only `propext`, `Classical.choice`, and `Quot.sound`.
