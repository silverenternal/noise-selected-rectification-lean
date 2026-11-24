# Finite-head uniformization (2026-09-25)

`N2FiniteHeadUniformLimit20260925.lean` proves
`eventually_forall_finset_dist_lt`: for a finite selected head, individual
cellwise limits imply one eventual noise neighbourhood on which every head
cell is within a prescribed metric tolerance of its own limit.

This is the exact finite-head quantifier step needed after the uniform
`N1PureDimensionalFiniteHeadTail20260925` extraction.  It does not prove any
cellwise limit, compact physical realization, or countable tail estimate.

Validation:

```text
lake env lean Research/NoiseSelectedRectification/N2FiniteHeadUniformLimit20260925.lean
```

The declaration has no `sorryAx`; its kernel dependencies are only
`propext`, `Classical.choice`, and `Quot.sound`.
