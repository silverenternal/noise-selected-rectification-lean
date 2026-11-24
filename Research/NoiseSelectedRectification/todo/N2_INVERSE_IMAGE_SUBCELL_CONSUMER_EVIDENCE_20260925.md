# N2 inverse-image source-subcell consumer (2026-09-25)

`P2NSRSInverseImageSubcellConsumer20260925.lean` provides the downstream
consumer for a measurable source subcell `cell` of a local chart source.
Given `cell ⊆ chart.source` and explicit inverse agreement
`Xi q = chart.symm q` on `chart '' cell`, the theorem
`measurable_and_integralOn_inverse_chart_image_eq_sourceSubcell` proves

```
MeasurableSet (Xi '' (chart '' cell))
∧ ∫ z in Xi '' (chart '' cell), g z = ∫ z in cell, g z.
```

A multiplicative test-factor variant is provided for scalar observables.
The result is kernel-checked and has only the project trusted boundary
(`propext`, `Classical.choice`, `Quot.sound`).

This is an actual source-subcell assembly middleware: a caller may choose a
chart image as an auxiliary coordinate cell while recovering exactly the
allocated physical source subset.  The chart-source inclusion and inverse
agreement remain hypotheses; disjointification alone does not establish them,
so the global allocation-to-COV bridge remains an open interface.
