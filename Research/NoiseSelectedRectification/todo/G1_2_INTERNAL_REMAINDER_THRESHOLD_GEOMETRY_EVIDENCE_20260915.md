# G1-2 internal-remainder threshold geometry

Date: 2026-09-15

Status: **passed as a conditional geometric-to-posterior bridge.**

`P2NSRSInternalRemainderThresholdGeometry.lean` adds three kernel-checked
steps around the existing actual posterior residual tail:

1. A moving ambient remainder with a fixed positive residual lower bound
   `level <= ||residual z||` is eventually contained in every prescribed
   logarithmic superlevel
   `residualThreshold q a epsilon <= ||residual z||`.
2. That containment composes directly with the attained-minimum-rank actual
   posterior contraction theorem, yielding an eventual bound
   `posterior(remainder epsilon) <= C * epsilon^a` for every `a > 0`, and
   posterior mass tending to zero.
3. A compact ambient set `C` with
   `zeroFibre intersection C subset interior R` supplies the fixed gap on
   `C \\ interior R`; any remainder contained in that omitted compact part
   inherits the result.

The compact result uses the existing continuous-residual extreme-value
argument.  It is a sufficient condition for a concrete model or finite head;
it is not derived from generic NSR-S allocation, least-index ownership, or
an empty own trace.  In particular it does not discharge the known internal
allocated-remainder obstruction or establish a general `G_q` allocation.

Verification from repository root:

```sh
lake env lean Research/NoiseSelectedRectification/P2NSRSInternalRemainderThresholdGeometry.lean
lake build Research.NoiseSelectedRectification.P2NSRSInternalRemainderThresholdGeometry
```

The focused replay reports only `propext`, `Classical.choice`, and
`Quot.sound` for each exported declaration.
