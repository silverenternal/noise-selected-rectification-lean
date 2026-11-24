# R7 exact critical-root selection semantic audit

`R7CriticalRootSelection20260924` concerns exactly

```text
scalarLogTailPhase 1 L ((1 : ℝ) / 2) T.
```

It does not use the distinct three-argument phase from
`R7LogTailScalarPhaseFactorization`.  The selected sequence is indexed by
`n : ℕ`, and its equation uses `L = (n : ℝ)`, matching the downstream
critical hypotheses literally.

The existence proof consumes only `0 ≤ L`.  Its root lies on the physical
half-line because the IVT interval starts at zero.  The exponential upper
bracket is a proof device and is not asserted as the manuscript cutoff scale
or a sharp asymptotic estimate.

Classical choice selects the sequence only after existence is proved.
`criticalRootSequence_eq_of_nonneg_root` proves that every nonnegative root is
equal to the selected one, so the mathematical object is canonical despite
the implementation choice.

This closes root existence and sequence selection.  It does not prove a
closed-form root, manuscript priority, conventional TV, or any theorem whose
other hypotheses remain open.

