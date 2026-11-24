# R4 conventional setwise-TV evidence — 2026-09-24

Focused check:

```text
lake env lean Research/NoiseSelectedRectification/R4DensitySignedVariationBridge20260924.lean
```

passed.  Both printed proof terms depend only on standard Lean axioms
`propext`, `Classical.choice`, and `Quot.sound`; no `sorry` occurs in the new
module.  `git diff --check` also passed.

This verifies only the two middleware statements documented in the companion
audit.  It does not verify probability mass one, nonnegativity of the current
raw R4 expression, a Jordan-versus-vector-variation theorem, or a
supremum-over-events identity.
