# N2 parameter-dependent density tail consumer evidence (2026-09-26)

`N2PhysicalDensityVariableTailConsumer20260926.lean` extends the bounded
physical-density tail consumer to a family `w a` depending on the parameter.
One finite source-majorant budget and one finite uniform bound `C` still yield
a single finite head that works for every parameter `a` and every positive
target tolerance.

The theorem assumes the restricted measurability and a.e. bounds explicitly.
It does not construct the parameter-dependent density or prove NSR chart,
Hausdorff, coarea, or epsilon-dependent transport.

Focused validation:

```text
lake env lean Research/NoiseSelectedRectification/N2PhysicalDensityVariableTailConsumer20260926.lean
```

Only `propext`, `Classical.choice`, and `Quot.sound` occur in the exported
proof dependencies.
