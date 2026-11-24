# G2-3 disjoint restricted-head domination (2026-09-19)

`G2_3DisjointRestrictedHeadDomination20260919.lean` proves a concrete sufficient
condition for the missing finite-head domination interface.  For a countable
pairwise-disjoint measurable family of physical pieces `piece i`, the measure
sum of restrictions

```text
Measure.sum (fun i => law.restrict (piece i))
```

is exactly `law.restrict (⋃ i, piece i)` by
`Measure.restrict_iUnion`, and therefore is bounded above by `law` via
`Measure.restrict_le_self`.  The finite form specializes the index type to a
finite subtype, so a finite pairwise-disjoint measurable allocation is also
dominated.

Validation:

```text
lake env lean Research/NoiseSelectedRectification/G2_3DisjointRestrictedHeadDomination20260919.lean
```

The trusted-boundary audit accepts only `propext`, `Classical.choice`, and
`Quot.sound`.  This is a measure-level sufficient condition; the project still
lacks the NSR-S proof that its physical allocated pieces are pairwise disjoint,
measurable, and that the finite head is exactly this restriction sum.  Thus
G2-3 remains `in_progress`.
