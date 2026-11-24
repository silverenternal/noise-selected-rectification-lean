# R7 finite weighted tagged square transport — 2026-09-23

Status: **passed for separate measurable square-coordinate weights on finite
windows; full R7 joint posterior transport remains open.**

`R7FiniteWeightedTaggedSquareTransport20260923.lean` combines the weighted
square-coordinate theorem with the prior tagged reassembly.  For each
`0 < a ≤ b`, and independently measurable weights `w₊(t)` and `w₋(t)`, it
checks

\[
 \operatorname{map}(x\mapsto(x^2,\operatorname{sign}x)
 \bigl(\mu_{+,w_+}+\mu_{-,w_-}\bigr)
 = \operatorname{map}(t\mapsto(t,1))\nu_{w_+}
 + \operatorname{map}(t\mapsto(t,-1))\nu_{w_-}.
\]

The proof transports `withDensity` first through `squareSignMap`, then
through each tag embedding, and uses the earlier finite signed-square map
theorem.  Thus the branch weights remain separate and no unverified
identification of the two inverse branches is made.

This encompasses every finite-window component that depends on `x` through
`x²` after a branch is fixed.  The active R7 raw density is still jointly
dependent on `y`; the parameter-dependent normal coordinate, the full
unbounded/origin-touching target, and posterior normalization identification
are not consequences of this result.

Focused check passed:

```sh
lake env lean Research/NoiseSelectedRectification/R7FiniteWeightedTaggedSquareTransport20260923.lean
```

All three exported theorems have only `propext`, `Classical.choice`, and
`Quot.sound` in their printed axiom boundary.
