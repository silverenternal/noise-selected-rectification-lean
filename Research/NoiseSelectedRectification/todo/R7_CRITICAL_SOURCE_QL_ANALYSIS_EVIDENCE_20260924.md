# R7 transcribed critical `q_L`: analytic producer evidence

`R7CriticalSourceQLAnalysis20260924.lean` proves two local facts for the
equation-(17) transcription:

- `criticalSourceQL_pos`: `q_L(r)>0` when `A>0`, `r>0`, and the scalar
  equation-(49) normalizer is positive.
- `aestronglyMeasurable_criticalSourceQL_Ioi`: the scalar function is
  AEStronglyMeasurable for `volume.restrict (Ioi 0)`.

The continuity proof is restricted to `r>0`, where
`1 - exp(-A*r)` is strictly positive.  It does not assert endpoint
regularity at zero.

This module is registered in both `lakefile.lean` and
`scripts/NSRTrustedBoundary.lean`.  Focused validation passed:

```text
lake build Research.NoiseSelectedRectification.R7CriticalSourceQLAnalysis20260924
```

The printed theorem axioms contain only `propext`, `Classical.choice`, and
`Quot.sound`.  No theorem proves integrability, scalar mass one, correspondence
of the scalar integral with `scalarEquation49K`, a branch-summed mass identity,
TV, Scheffe, or a limit.
