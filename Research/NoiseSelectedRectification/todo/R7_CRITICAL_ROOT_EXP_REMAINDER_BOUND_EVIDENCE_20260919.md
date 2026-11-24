# R7 critical-root exponentiated remainder bound (2026-09-19)

## Registered artifact

`R7CriticalRootExpRemainderBound20260919.lean` is registered in
`lakefile.lean` and imported by `scripts/NSRTrustedBoundary.lean`.

## Verified statements

For every real `x` with `|x| ≤ 1`, the kernel-checked estimate

```text
|Real.exp x - 1 - x| ≤ x ^ 2
```

is obtained from Mathlib's `Real.norm_exp_sub_one_sub_id_le`.  Applying the
second-order critical-root logarithmic remainder

```text
log (T n / (2*n)) - log (2*n)/(2*n)
```

shows that eventually the corresponding exponentiated remainder obeys the
same explicit quadratic error bound.  The square of the logarithmic remainder
is also proved to tend to zero.

## Scope/disposition

This is a fixed-scalar quantitative refinement.  It assumes the existing
nonnegative critical-root and exact scalar phase hypotheses, and makes no
claim about a general NSR-S normalizer, moving matrix field, posterior law,
or phase selection theorem.

## Validation

Standalone `lake env lean` succeeds with only the trusted axioms
`propext`, `Classical.choice`, and `Quot.sound`.  Full FlowA, trusted-boundary,
coverage, and whitespace checks are run after integration.
