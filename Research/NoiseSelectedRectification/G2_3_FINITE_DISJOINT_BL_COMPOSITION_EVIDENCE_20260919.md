# G2-3 finite disjoint BL composition evidence (2026-09-19)

## Kernel-checked artifact

`G2_3FiniteDisjointBLComposition20260919.lean` registers:

* `finite_disjoint_sum_eq_union_restriction`: a finite subtype of pairwise
  disjoint measurable pieces has summed restricted measure exactly equal to
  restriction to the piece union;
* `tendsto_finite_disjoint_piece_observable_difference`: for a finite law,
  if the complementary mass of the union tends to zero, every fixed unit
  bounded-Lipschitz test has law integral minus finite disjoint-head integral
  tending to zero.

The proof composes `G2_3DisjointRestrictedHeadDomination20260919`'s measure
level interface with `G2_3RestrictedSequenceBLObservable20260919`.  Focused
verification:

```text
lake env lean Research/NoiseSelectedRectification/G2_3FiniteDisjointBLComposition20260919.lean
```

The resulting declarations use only `propext`, `Classical.choice`, and
`Quot.sound` in their transitive axiom reports.

## Scope and remaining obligation

This is a conditional measure-level composition.  It assumes the finite
pieces are measurable and pairwise disjoint and assumes the complementary
union mass tends to zero.  It does not prove those properties for an actual
NSR-S allocation, nor does it identify the finite head with the model's
posterior head.  G2-3 therefore remains `in_progress` until those geometric
and posterior-identification obligations are supplied.
