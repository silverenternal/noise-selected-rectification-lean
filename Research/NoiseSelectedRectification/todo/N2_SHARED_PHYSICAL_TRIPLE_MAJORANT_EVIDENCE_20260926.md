# N2 shared physical triple-majorant evidence (2026-09-26)

## Closed atom

`N2SharedPhysicalTripleMajorant20260926.lean` proves
`exists_finset_uniform_triple_majorant_tail_lt_of_single_budget`.
Given one finite ENNReal cell-envelope budget, three parameter-dependent
restricted families, common-cell containment, restricted measurability, and
a.e. domination by that envelope, one finite head controls the sum of all
three restricted lintegral tails uniformly in the parameter.

The proof groups the first two families, applies the checked two-family
shared-majorant theorem with the doubled envelope, and uses ENNReal finiteness
of the doubled budget.  It is useful for evidence, bounded-Lipschitz, and a
third cemetery/error observable.  No physical chart, Hausdorff/coarea
transport, or epsilon-dependent domination is inferred.

## Verification

```text
lake env lean Research/NoiseSelectedRectification/N2SharedPhysicalTripleMajorant20260926.lean
```

Passed.  The trusted dependency report contains only `propext`,
`Classical.choice`, and `Quot.sound`.

## Boundary

This is an analytic finite-head consumer.  It does not discharge the active
N2 physical image/Hausdorff transport, source-to-physical absolute
continuity, or construction of the common envelope.
