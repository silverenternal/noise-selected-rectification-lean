# R7 critical head primitive derivative: blocked formalization record

**Date:** 2026-09-15  
**Status:** `blocked` for this Lean atom; no theorem module is retained and no manuscript or registry claim is supported by this record.

## Exact target

For real `T` and `t > 0`, formally verify the pointwise identity

\[
\frac{d}{dt}\left[\frac{e^{t-T}(1+T)\sqrt t}{(1+t)^{3/2}}\right]
=\frac{e^{t-T}(1+T)}{2\sqrt t(1+t)^{3/2}}\frac{2t^2+1}{1+t}.
\]

The prospective Lean encoding represented `(1+t)^(3/2)` by
`(Real.sqrt (1 + t)) ^ 3`; this agrees with the displayed positive-real quantity only under the stated positivity side condition.

## Existing mathematical derivation (unverified Lean work)

At `t > 0`, logarithmic differentiation gives

\[
1 + \frac1{2t}-\frac3{2(1+t)}=\frac{2t^2+1}{2t(1+t)}.
\]

Multiplication by the displayed primitive yields the target right-hand side. This is a hand derivation only. It has **not** been admitted as a Lean theorem and supplies no integration result.

## Concrete Lean blocker observed

The attempted standalone module used `HasDerivAt.sqrt`, `.pow`, and `.div`. Lean constructed the quotient-rule derivative, but the proof did not close these required normalizations:

1. Extensional equality between the composed functions produced by `HasDerivAt.comp` and the explicit functions `fun x => Real.exp (x - T)` and `fun x => Real.sqrt (1 + x)`.
2. Normalization of the quotient-rule numerator into `criticalHeadKernel T t * ((2 * t^2 + 1) / (1+t))`.
3. Cancellation of powers of `Real.sqrt (1+t)` using its nonzero/positive certificate, while retaining the independently needed `Real.sqrt t ≠ 0`.

The failed module emitted unresolved goals and therefore depended on `sorryAx` in `#print axioms`. It was deleted rather than retained as evidence. No registry, trusted-boundary list, execution ledger, or manuscript status was changed by this blocked attempt.

## Next admissible route

A later proof should first establish reusable pointwise algebra lemmas for positive square roots, then use `simpa [Function.comp_def]` to normalize the derivative constructors, and only then invoke `field_simp` with explicit nonzero certificates. The pointwise derivative must compile with no `sorryAx` before it can be used in any integral comparison.
