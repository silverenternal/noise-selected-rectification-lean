# Restricted small-noise limit middleware (2026-09-25)

The Lean module `P2RestrictedSmallNoiseLimitMiddleware20260925.lean` proves the
subtraction step needed after a full physical rectangle has been decomposed into
an allocated tangent subcell and a measurable remainder.

* `tendsto_sub_of_tendsto_and_tendsto` derives the limit of `f - g` from the
  two component limits.
* `tendsto_restricted_integral_of_full_and_remainder` specializes this to a
  full rescaled integral and a remainder tending to zero.

This is an analytic middleware theorem only. It does **not** identify an
arbitrary certified tangent cell with a full rectangle, prove a measurable
decomposition, or provide the remainder estimate. Those geometric obligations
remain explicit N2/N3 tasks.

Validation:

```text
lake env lean Research/NoiseSelectedRectification/P2RestrictedSmallNoiseLimitMiddleware20260925.lean
```

Kernel axioms reported are `propext`, `Classical.choice`, and `Quot.sound`; no
`sorryAx` occurs.
