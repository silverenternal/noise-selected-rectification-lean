# P2 physical subcell limit middleware (2026-09-25)

`P2ActualPhysicalSubcellLimitMiddleware20260925.lean` adds a kernel-checked
bridge for the remaining allocation-cell interface.  If a full physical set
`S` decomposes as a selected allocation subcell `A` plus a remainder `R`, and
the normalized integral on `R` tends to zero, then the normalized integral on
`A` has the same limit as the full set.  The union form derives the required
decomposition from measurable almost-everywhere disjointness and integrability.

The theorem deliberately leaves the geometric decomposition and remainder
estimate as explicit hypotheses; it does not identify an arbitrary
disjointified tangent cell with a full physical rectangle.  This is the exact
middleware needed once those two geometric obligations are supplied.

Validation:

```text
lake env lean Research/NoiseSelectedRectification/P2ActualPhysicalSubcellLimitMiddleware20260925.lean
```

All three declarations report only `propext`, `Classical.choice`, and
`Quot.sound` in `#print axioms`; no `sorryAx` occurs.
