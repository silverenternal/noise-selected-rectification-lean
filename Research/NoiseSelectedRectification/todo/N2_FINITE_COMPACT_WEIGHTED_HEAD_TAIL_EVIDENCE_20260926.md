# N2 compact weighted finite-head/tail consumer (2026-09-26)

`N2FiniteCompactWeightedHeadTail20260926.lean` composes the bounded-weight
allocated-tail theorem with the compact-head theorem.  For a typed physical
`Spec`, a common finite `head` has compact cell union and, uniformly for all
small positive noise levels, its complement has weighted normalized integral
below any positive ENNReal tolerance.  The proof takes the normalized
restricted likelihood as a family bounded cellwise by `allocatedMass`; the
weight is only required to be bounded by a finite `C`.

The result is a genuine finite-head physical-tail consumer, but all geometric
certificates remain explicit caller data: `hdom` is the normalized envelope
bound and `hcompact` is cell compactness.  It does not prove image
identification, Hausdorff/coarea transport, or epsilon-dependent domination
for the current NSR allocation.

Verification:

```sh
lake env lean Research/NoiseSelectedRectification/N2FiniteCompactWeightedHeadTail20260926.lean
```

passes with no `sorryAx` (only `propext`, `Classical.choice`, and `Quot.sound`).
