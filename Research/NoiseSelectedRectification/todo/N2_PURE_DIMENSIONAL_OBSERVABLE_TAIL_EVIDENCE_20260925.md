# Observable tail transport on the uniform finite head (2026-09-25)

`N2PureDimensionalObservableTail20260925.lean` proves two generic same-index
sequence inequalities.  If an observable cell mass is bounded by a fixed
finite `ENNReal` constant times the certified finite-noise cell mass, then its
complement `tsum` is bounded by the same constant times the certified tail;
with a positive finite constant, a strict certified tail bound gives a strict
observable tail bound.

This is the scalar/bounded-test reassembly middleware for the uniform finite
head.  The required per-cell observable bound is explicit.  The theorem does
not identify a physical numerator with `certifiedFiniteNoiseMass` and does not
claim a posterior or small-noise limit.

Validation:

```text
lake env lean Research/NoiseSelectedRectification/N2PureDimensionalObservableTail20260925.lean
```

Both declarations have only `propext`, `Classical.choice`, and `Quot.sound`
in their kernel axiom report, with no `sorryAx`.
