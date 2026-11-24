# G2-1 countable assembly disjointness countermodel (2026-09-19)

`G2_1CountableAssemblyDisjointnessCountermodel20260919.lean` is a
kernel-checked obstruction for the global area/coarea bookkeeping step.  On
`ℝ`, let every countable cell be `{0}` and use `Measure.dirac 0`.  Each cell
is Borel and their union is `{0}`, so the union has mass `1`; the countable
sum of the individual masses is `∞`.  The cells are not pairwise disjoint.

The theorem therefore proves that measurability plus countable covering is
insufficient for the `measure_iUnion`/`tsum` bridge used by
`P2NSRSCountablePhysicalBaseAreaAggregation`.  Pairwise disjoint physical
base ownership (or an equivalent bounded-multiplicity correction) is a real
G2-1 premise.  This is an abstract measure model, not an NSR-S instance and
does not refute a separately established ownership theorem.

Validation:

```text
lake env lean Research/NoiseSelectedRectification/G2_1CountableAssemblyDisjointnessCountermodel20260919.lean
```

The module is registered in `lakefile.lean` and
`scripts/NSRTrustedBoundary.lean`.  G2-1 remains `in_progress` because the
actual allocation-to-Hausdorff image/coarea identity is still unproved.
