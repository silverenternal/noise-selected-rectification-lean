# N1 intrinsic `G_q` finite-family tail consumer (2026-09-27)

Lean module: `N1IntrinsicGqFiniteFamilyTailConsumer20260927.lean`.

The theorem `exists_uniform_finite_family_intrinsicGq_tail` consumes a finite
family of nonnegative local contributions.  If their aggregate at cell `i` is
bounded by `constant * intrinsicGqCellMass mu gq cell i`, and the cells are
measurable and pairwise disjoint while `gq` is integrable and nonnegative a.e.,
one index `N` makes every member's countable tail smaller than `eta`.  The
proof derives summability from the single intrinsic field, then compares each
family member with the aggregate tail.

The hypothesis `haggregate_le` is the explicit physical/comparison interface.
It is not derived here and must be supplied by an actual normal-chart or
physical transport argument.  Consequently this result does not close generic
physical transport, coarea/Hausdorff identification, compact-head limits, or
posterior assembly.

Validation:

```text
lake env lean Research/NoiseSelectedRectification/N1IntrinsicGqFiniteFamilyTailConsumer20260927.lean
```

passes.  Printed axioms are only `propext`, `Classical.choice`, and
`Quot.sound`; there is no `sorryAx` or custom axiom.
