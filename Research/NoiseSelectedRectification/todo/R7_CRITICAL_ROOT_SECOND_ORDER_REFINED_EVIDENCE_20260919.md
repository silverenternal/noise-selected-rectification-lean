# R7 refined critical-root expansion (2026-09-19)

`R7CriticalRootSecondOrderRefinedAtom20260919.lean` adds a kernel-checked
second-order scalar asymptotic for the literal critical equation at natural
cutoffs.  For every nonnegative selected root `T n` satisfying
`scalarLogTailPhase 1 n (1/2) (T n) = 0`, it proves

```text
T n - 2 n - log (2 n) → 0.
```

The proof first derives `T n → +∞` from the exact lower bound `2 n ≤ T n`.
It then combines `log (T n + 1) - log (T n) → 0` with the existing
kernel-checked scale result `log (T n) - log (2 n) → 0`, and uses the exact
root identity `T n - 2 n = log (1 + T n)`.  The module is registered in
`lakefile.lean` and imported by `scripts/NSRTrustedBoundary.lean`.

Validation:

```text
lake build Research.NoiseSelectedRectification.R7CriticalRootSecondOrderRefinedAtom20260919
```

passed (8762 jobs; only the permitted `propext`, `Classical.choice`, and
`Quot.sound` axioms occur).  This is an explicit scalar critical-family
result and does not establish the general NSR-S phase bridge, posterior law,
or total-variation convergence.
