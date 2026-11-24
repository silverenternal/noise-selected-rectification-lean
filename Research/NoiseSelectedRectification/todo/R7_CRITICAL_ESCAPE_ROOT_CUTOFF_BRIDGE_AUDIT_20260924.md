# R7 critical-root to h/g cutoff bridge — semantic audit (2026-09-24)

## Object alignment

The scalar phase root takes a **raw cutoff** `T`. The h/g formula takes the
**logarithmic escape scale** `A`. These are not interchangeable. The registered
bridge therefore has the type

```lean
scalarLogTailPhase 1 L (1 / 2) T = 0 → 0 ≤ T →
  A = Real.log (1 + T) → criticalEscapeG A = 2 * L
```

The `A = log(1+T)` premise is retained explicitly. In particular the theorem
does not establish `criticalEscapeG T = 2*L`.

## Proven scope

Only a pointwise real algebraic equality is proven. The predecessor density
middleware may consume its conclusion as its supplied `hcutoff` premise.

## Excluded scope

No root existence, uniqueness use, root-selection/indexing, positivity of
`A`, TeX `q_L` identification, pushforward/reference alignment, integration,
normalization, convergence, conventional total variation, or priority claim
is established.
