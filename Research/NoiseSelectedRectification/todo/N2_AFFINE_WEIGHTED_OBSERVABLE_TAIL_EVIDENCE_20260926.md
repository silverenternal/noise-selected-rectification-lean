# N2 affine weighted bounded-observable tail (2026-09-26)

`N2AffineWeightedObservableTail20260926.lean` adds a weighted observable-tail
adapter.  For a pointwise bounded nonnegative observable on each affine
physical cell, its cell integral against the explicit physical weight is
bounded by the bound times the physical cell mass.  Combining this with the
same-cell affine mass estimate and an explicit weighted encoded-H¹ summability
certificate yields one finite head with arbitrarily small weighted observable
tail.

The observable bound and weighted H¹ summability are caller premises.  The
module does not prove physical/coarea transport, posterior identification, or
summability of the full unweighted tangent-axis H¹ reassembly.

Verification:

```sh
lake env lean Research/NoiseSelectedRectification/N2AffineWeightedObservableTail20260926.lean
```

passes without `sorryAx`; only standard `propext`, `Classical.choice`, and
`Quot.sound` axioms occur.
