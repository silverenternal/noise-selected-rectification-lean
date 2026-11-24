# N3 finite-head support necessity obstruction (2026-09-26)

`N3FiniteHeadSupportNecessity20260926.lean` gives an exact countable
countermodel for removing the finite-support premise from the N3
cell-complement finite-head interface. For singleton cells indexed by `ℕ`,
every finite head misses a nonempty cross-cell singleton away from the
distinguished cell `{0}`. Thus countability alone cannot provide a finite
support containing all nonempty cross-cell pieces.

This is a negative boundary atom. It does not assert anything about the
actual NSR-S physical allocation; the finite-support or cell-exclusion
hypothesis remains an explicit caller condition.

Focused verification:

```text
lake env lean Research/NoiseSelectedRectification/N3FiniteHeadSupportNecessity20260926.lean
```
