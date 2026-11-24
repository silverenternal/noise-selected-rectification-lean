# G2 compact-core and countable-tail aggregation

Date: 2026-09-15

Status: **kernel-checked analytic terminal interface; G2-2 remains open.**

`P2CompactCoreCountableTailAggregation.lean` proves two exact terminal
aggregation facts.  The first combines a finite compact-core eventual mass
bound with a measurable, pairwise disjoint physical tail that has a single
simultaneous eventual summable budget.  The second proves that the actual
mass of the shifted tail union tends to zero along its finite exhaustion.

The hypotheses deliberately demand estimates for physical tail pieces and a
common eventual quantifier across all indices.  Separate pointwise-in-index
local asymptotics cannot be intersected to obtain this.  Thus the module
removes the remaining analytic summation step once a measurable, single-use
physical charge transport is derived, but it does not derive that transport
or close G2-2.

```sh
lake build Research.NoiseSelectedRectification.P2CompactCoreCountableTailAggregation
lake env lean scripts/NSRTrustedBoundary.lean
```
