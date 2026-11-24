# G3-1 static weak-PDE non-uniqueness obstruction

`P3StaticWeakPDENonuniquenessObstruction20260918.lean` defines two scalar
constant state paths `statePath 0` and `statePath 1`, a state-independent noise
curve, and state-independent weak test residuals. Lean proves that both paths
have the same noise curve, every weak test residual vanishes for both, and the
paths are distinct; therefore those data do not imply a unique static limit.

This is an abstract finite-dimensional obstruction, not an NSR-S counterexample.
It records the missing G3-1 obligations: state-sensitive weak source
identification, compactness, and a uniqueness/stationarity principle.

Verification:

```text
lake env lean Research/NoiseSelectedRectification/P3StaticWeakPDENonuniquenessObstruction20260918.lean
```

The file is registered in `lakefile.lean` and imported by
`scripts/NSRTrustedBoundary.lean`.
