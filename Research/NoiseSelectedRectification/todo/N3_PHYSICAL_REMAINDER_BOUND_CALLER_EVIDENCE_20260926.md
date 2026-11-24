# N3 physical remainder bound caller (2026-09-26)

`P2N3PhysicalRemainderBoundCaller20260926.lean` closes the analytic caller
for the second-stage fixed-cell ratio bridge.  Given a measurable promoted
allocation cell `A ⊆ S`, full-set normalized numerator and denominator limits,
and explicit nonnegative majorants for the normalized complementary integrals
that tend to zero, `tendsto_setIntegral_ratio_of_subset_of_bounds` proves the
same normalized ratio limit on `A`.

The proof uses `squeeze_zero'` for both complementary integrals and then the
existing literal-remainder decomposition.  The geometric obligations remain
explicit: the theorem does not claim that disjointification preserves an
inverse-chart image, nor does it manufacture the majorants.  It is therefore a
direct caller for a future off-fibre/physical-tail estimate with no hidden
axioms.

Validation:

```text
lake env lean Research/NoiseSelectedRectification/P2N3PhysicalRemainderBoundCaller20260926.lean
```

The declaration reports only `propext`, `Classical.choice`, and `Quot.sound`.
