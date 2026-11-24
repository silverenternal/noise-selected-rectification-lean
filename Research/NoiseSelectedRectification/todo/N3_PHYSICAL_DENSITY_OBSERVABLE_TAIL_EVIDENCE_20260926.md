# N3 physical density observable-tail consumer evidence (2026-09-26)

`N3PhysicalDensityObservableTail20260926.lean` composes the parameter-
dependent bounded-density mass-tail consumer with a nonnegative observable
bounded by `B`.  One source majorant budget and uniform bounds on the density
and observable produce one finite head whose physical observable tail is below
any prescribed positive `δ`, uniformly over the parameter.

The result retains restricted measurability, a.e. domination, density bounds,
and all physical chart/transport certificates as caller hypotheses.  It is an
analytic N3 consumer and does not prove the actual NSR physical density or a
posterior limit.

Focused validation:

```text
lake env lean Research/NoiseSelectedRectification/N3PhysicalDensityObservableTail20260926.lean
```

The proof uses only `propext`, `Classical.choice`, and `Quot.sound`.
