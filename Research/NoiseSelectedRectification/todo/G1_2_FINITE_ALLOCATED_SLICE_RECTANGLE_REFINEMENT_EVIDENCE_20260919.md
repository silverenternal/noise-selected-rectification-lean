# G1-2 finite allocated slice rectangle refinement evidence (2026-09-19)

`P2NSRSFiniteAllocatedSliceRectangleRefinement.lean` is a kernel-checked
slice-side bookkeeping atom. Given a finite allocated literal zero-slice head,
a measurable finite rectangle cover, and an explicit finite-support condition,
it proves that disjointified rectangle pieces are measurable, pairwise disjoint,
contained in their rectangles, and reassemble the head exactly. It also proves
exact finite additivity for the intrinsic slice measure.

The theorem only refines an already allocated zero-slice head. It does not
cover ambient source heads, compare ambient Gaussian mass with slice charge,
provide local-COV source containment, or prove the global G1-2/G2-1 image and
coarea bridge.

Validation:

```text
lake env lean Research/NoiseSelectedRectification/P2NSRSFiniteAllocatedSliceRectangleRefinement.lean
```

The declarations depend only on `propext`, `Classical.choice`, and
`Quot.sound`. Full registration replay is recorded in the execution ledger.
