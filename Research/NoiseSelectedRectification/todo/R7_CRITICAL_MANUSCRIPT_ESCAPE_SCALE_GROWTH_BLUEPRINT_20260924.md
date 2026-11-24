# R7 critical manuscript escape-scale growth — blueprint

**Stage:** 02 coordinate/reference alignment.  
**Status:** in_progress.

## Exact atom

For a supplied nonnegative selected sequence `T : ℕ → ℝ` satisfying the
critical phase-root equation at cutoff `n`, prove

```lean
Tendsto (fun n => criticalManuscriptEscapeScale (T n)) atTop atTop
```

The result supplies only divergence of the named logarithmic coordinate scale.
It is a producer lemma for later escape-window asymptotics, not a
posterior-density or conventional-TV statement.

## Preconditions and kernel path

1. `tendsto_critical_roots_at_nat_cutoff` supplies `T n → +∞`.
2. Addition by the constant `1` preserves convergence to `+∞`.
3. `Real.tendsto_log_atTop` gives the stated scale divergence.

## Failure and retirement gate

No selected-root existence or uniqueness is inferred: the theorem remains
conditional on the given nonnegative root sequence.  It does not align a
separate manuscript `A_n`, establish a full-posterior-to-uniform density limit,
or identify setwise TV/Scheffé.
