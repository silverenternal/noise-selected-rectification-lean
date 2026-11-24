# R4 Exterior-to-Quartic Ratio Check

Focused validation command:

```text
lake env lean Research/NoiseSelectedRectification/P2TwoContactExteriorRatio.lean
```

Result: passed on 2026-09-14.  The emitted `#print axioms` reports for both
new theorems contain `propext`, `Classical.choice`, and `Quot.sound`, with no
`sorryAx` or custom axiom.
