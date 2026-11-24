# R7 critical-root logarithmic ratio correction (2026-09-19)

## Artifact

`Research.NoiseSelectedRectification.R7CriticalRootLogRatioCorrection20260919`

## Kernel-checked results

For every nonnegative selected literal critical root family `T : ℕ → ℝ`
with `scalarLogTailPhase 1 (n : ℝ) (1/2) (T n) = 0`, the leading root
asymptotic implies `log (T n / (2*n)) → 0`.  The module also proves the
equivalent logarithmic difference form `log (T n) - log (2*n) → 0`, using
eventual positivity of the selected root and `Real.log_div`.

Using the checked normalized second-order root expansion, it further proves
the refined correction

```text
log (T n / (2*n)) - log (2*n)/(2*n) → 0.
```

This follows from the first-order remainder `log x - (x-1) → 0` at `x=1`
and the additive root expansion, with no unproved asymptotic interchange.

Both declarations are checked without `sorryAx`; only standard classical,
propositional, and quotient axioms remain in `#print axioms`.

## Scope and status

This is a fixed scalar natural-cutoff normalizer-ratio atom.  It does not
construct or identify an NSR-S normalizer, moving phase, posterior law, or TV
limit.  R7 remains `priority_unverified`.

## Verification

```sh
lake env lean Research/NoiseSelectedRectification/R7CriticalRootLogRatioCorrection20260919.lean
lake build Research.NoiseSelectedRectification.R7CriticalRootLogRatioCorrection20260919
```
