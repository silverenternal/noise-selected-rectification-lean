# N3 rescaled-limit posterior tail adapter (2026-09-25)

`P2NSRSPromotedComplementTail.lean` now contains
`promotedComplement_posteriorWeight_tendsto_zero_of_rescaled_limit`.

Given one literal promoted allocation cell `n` whose positive-noise
likelihood integral divided by `epsilon^q` tends to `L > 0`, the theorem
first applies
`eventually_residualEvidence_ge_selectedCell_floor_of_rescaled_limit` to
obtain the eventual full-evidence floor `(L/2) * epsilon^q`.  It then feeds
that eventual (not global-in-noise) bound into
`energyGapPosteriorRegionWeight_tendsto_zero_of_eventual_evidence`.  The
result is convergence to zero of the genuine normalized posterior mass of
the exact promoted allocation complement.

This is a conditional N3 middleware theorem.  It does not prove the local
cell limit, identify an arbitrary disjointified tangent subcell with a full
physical rectangle, or provide the scalar/BL numerator limits.

Validation:

```text
lake build Research.NoiseSelectedRectification.P2NSRSPromotedComplementTail
```

The module builds successfully; trusted-boundary dependencies remain
`propext`, `Classical.choice`, and `Quot.sound` only.
