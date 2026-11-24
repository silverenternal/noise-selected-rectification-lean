# Evidence: R2 measurable moving product slab

`R2MovingProductSlabCell.lean` proves
`exists_measurable_movingProductSlab_in_commonInverseCell`.

For every literal clean-stratum point with local ownership and a compatible
Gaussian prior, it constructs positive `s` and `epsilon0` such that every
moving normal product slab with `0 < epsilon <= epsilon0` has all of:

- containment in the common inverse-COV closed ball;
- Borel measurability after the `WithLp.toLp` transport;
- Borel measurability of its literal local-inverse physical image;
- the same chart-target, inverse-agreement, and `C1` certificates used by
  the local Gaussian COV theorem.

Lean check:

```text
lake env lean Research/NoiseSelectedRectification/R2MovingProductSlabCell.lean
```

The check passed with only `propext`, `Classical.choice`, and `Quot.sound`.

The result closes the moving-cell containment and measurability subtask.  It
does not claim the scale-dependent COV identity, a prior-mass lower bound, or
an R2 posterior/sublevel conclusion.
