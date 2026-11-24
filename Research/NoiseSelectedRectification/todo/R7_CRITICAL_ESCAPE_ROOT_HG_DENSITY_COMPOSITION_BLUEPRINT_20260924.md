# R7 named raw-root to internal h/g density composition — blueprint

## Target

For a raw cutoff `T` with `0 ≤ T` and
`scalarLogTailPhase 1 L (1/2) T = 0`, a separately named positive scale
`A = log (1+T)`, a positive escape coordinate `r`, and positive
`scalarEquation49K L (1/2)`, prove the internal per-sign identity

```lean
criticalEscapeHGDensity L A (s, r) =
  ENNReal.ofReal (A / (2 * K_L) * h (A*r) * Dsoft (g (A*r) - g A))
```

## Predecessors and proof

1. `R7CriticalEscapeRootCutoffBridge20260924` turns the supplied raw root and
   scale equality into `criticalEscapeG A = 2 * L`.
2. `R7CriticalEscapeHGCutoffSubstitution20260924` consumes that exact equality
   with the retained positivity assumptions.

## Failure gate and scope

The proof must retain the raw root, nonnegative raw cutoff, named logarithmic
scale equality, positive scale/coordinate, and positive normalizer. It must
not construct, select, or index a root. The output is only a pointwise
internal per-sign `ENNReal` identity: no TeX `q_L`, reference/sign transport,
integration, normalization, limit, Scheffé, or total-variation conclusion.
