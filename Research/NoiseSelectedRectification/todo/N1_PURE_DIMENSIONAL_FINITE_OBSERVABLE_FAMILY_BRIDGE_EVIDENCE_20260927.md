# N1 finite-family bounded-observable finite-head bridge (2026-09-27)

Lean module: `N1PureDimensionalFiniteObservableFamilyBridge20260927.lean`

The theorem `exists_finset_uniform_finite_observable_family_tail_lt` upgrades
the bounded-weight pure-dimensional finite-head consumer from one index
observable to an arbitrary finite family.  For a finite type `κ`, it aggregates
`weight k i` over `k : κ`, applies the existing epsilon-uniform weighted tail
theorem once, and returns one certified allocation and one finite index head
for the whole family.  If `∑ k, weight k i ≤ C` and `C * η < δ`, the aggregate
omitted certified finite-noise mass is `< δ` for every positive noise
parameter.

This is a certified-cell ENNReal envelope result.  It does not identify a
physical compact head, prove coarea/Hausdorff transport, establish cellwise
small-noise limits, or assert any posterior limit.  Those interfaces remain
separate gates.

Validation:

```text
lake env lean Research/NoiseSelectedRectification/N1PureDimensionalFiniteObservableFamilyBridge20260927.lean
```

passes; printed axioms are only `propext`, `Classical.choice`, and
`Quot.sound` (no `sorryAx` or custom axiom).  The module is registered in
`lakefile.lean`.
