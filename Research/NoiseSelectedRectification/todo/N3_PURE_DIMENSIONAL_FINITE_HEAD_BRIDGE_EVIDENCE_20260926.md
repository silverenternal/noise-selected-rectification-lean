# N3 pure-dimensional finite-head bridge evidence (2026-09-26)

## Result

`N3PureDimensionalFiniteHeadBridge20260926.lean` proves
`exists_uniform_pureDimensionalOmittedMass_lt`.  Under the existing pure-
dimensional N1 interfaces (local ownership, nonempty zero fibre, stratum
dimensions, Gaussian prior, and finite closed-grid intrinsic `G_q` budget),
the certified allocation supplies one finite index head `H` such that the
real-valued omitted term

```
pureDimensionalOmittedMass ... H epsilon =
  (∑' i : {i // i ∉ H}, certifiedFiniteNoiseMass ... epsilon i).toReal
```

is `< δ` for every positive `epsilon`.  The proof uses the existing
`exists_finset_uniform_certifiedFiniteNoiseMass_tail` and converts the strict
finite `ENNReal` bound to `ℝ` only after establishing both terms are finite.
The declaration has no `sorryAx`.

## Exact scope

This is a scalar finite-head bridge.  It can provide the omitted-tail clause
needed by `P2N3FiniteHeadComplementAssembly20260926` once a caller proves that
its observable remainder is bounded by this `pureDimensionalOmittedMass`.
It does not identify certified tangent cells with physical chart images, prove
Hausdorff/COV transport, or provide the N3 cellwise numerator/denominator
limits.  The cemetery contribution and observable remainder inequality remain
explicit caller obligations.

## Verification

```
lake env lean Research/NoiseSelectedRectification/N3PureDimensionalFiniteHeadBridge20260926.lean
```

passes.  The printed theorem depends only on `propext`, `Classical.choice`, and
`Quot.sound`.

## Observable adapter

The same module also proves
`exists_finset_eventually_observable_omitted_lt_of_mass_tail`. Given an explicit
nonnegative observable remainder bounded by a scalar mass tail, the theorem
transfers a common finite-head mass estimate to the eventual omitted-term
estimate required by the N3 BL assembly. The observable domination remains a
caller premise; no physical transport or remainder estimate is inferred.

## Direct N1-to-N3 observable composition

`exists_uniform_pureDimensional_observable_omitted_lt` now composes the
certified N1 allocation and finite-head producer with an explicit
observable-to-mass bound. It returns one allocation and one finite head shared
by every bounded-Lipschitz test, with an eventual omitted bound below any
positive tolerance. The physical observable estimate remains an explicit
hypothesis.
