# N3 ratio absolute bound evidence (2026-09-26)

`N3RatioAbsoluteBound20260926.lean` proves
`eventually_abs_div_le_of_tendsto_pos`: if `num → N` and `den → D > 0`
along a filter, then eventually
`|num / den| ≤ (|N|+1)/(D/2)`.  The proof obtains the numerator bound from
`tendsto_order` after applying `Tendsto.abs`, obtains the denominator floor
from `N3RatioDenominatorPositiveGate20260926`, and applies `div_le_div₀`.

This is analytic ratio middleware only. It assumes the numerator and
 denominator limits and does not identify physical cells, tails, images,
 coarea, or a generic NSR-S posterior.

Focused check:

```text
lake env lean Research/NoiseSelectedRectification/N3RatioAbsoluteBound20260926.lean
```

Trusted dependencies are only `propext`, `Classical.choice`, and
`Quot.sound` (the module prints its declaration axioms).
