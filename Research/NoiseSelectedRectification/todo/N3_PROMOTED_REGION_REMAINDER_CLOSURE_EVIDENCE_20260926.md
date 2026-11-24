# N3 whole promoted-region remainder closure evidence (2026-09-26)

## Lean result

`N3PromotedRegionRemainderClosure20260926.lean` registers
`rescaled_promotedRegion_complement_likelihood_tendsto_zero`.  It specializes
the uniform-prior Gaussian gap envelope to the measurable complement of the
whole `nearLevelCanonicalAllocatedRegion`; the complement inclusion is
`Subset.rfl` after the whole-region choice, while measurability comes from the
canonical allocation theorem.  Thus its likelihood integral divided by every
finite `epsilon ^ q` tends to zero.

The companion
`norm_promotedRegion_complement_test_integral_le_gap` gives the corresponding
bounded-test envelope for the same whole-region complement, and
`rescaled_promotedRegion_complement_test_integral_tendsto_zero` converts that
envelope into a rescaled bounded-test numerator limit.

## Boundary

This is a genuine global promoted-region result.  It does not assert the same
containment for an individual allocated cell, and it does not provide cell
image identification, Hausdorff transport, or the N3 fixed-cell ratio limit.

## Verification

Focused Lean compilation succeeds; the two declarations depend only on
`propext`, `Classical.choice`, and `Quot.sound`, with no `sorryAx`.
