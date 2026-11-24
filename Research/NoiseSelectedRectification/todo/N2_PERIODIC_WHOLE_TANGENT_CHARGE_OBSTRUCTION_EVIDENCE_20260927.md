# Periodic nonlinear whole-tangent charge obstruction

`N2PeriodicWholeTangentChargeObstruction20260927.lean` proves a uniform
intrinsic normal-Gram ceiling on the **literal periodic zero fibre**. On the
rank-one sheet, the existing exact formula gives a bound `≤ sqrt 2 ≤ π`;
at each isolated rank-two point, the exact Gram is `π`. Since every actual
canonical selected base belongs to one of these literal strata, its
intrinsic Gram is at most `π`, conditional on the selected allocation's
explicit `hnonescape` premise.

The new F-side middleware in `N2WholeTangentGramObstruction20260927.lean`
identifies the *complete* rank-selected Euclidean product derivative Gram
with the skeleton's intrinsic normal Gram at **every** point. Consequently,
for any Gaussian-compatible prior and nonempty periodic zero fibre,
`periodic_explicitSublevelCharges_tsum_eq_top` proves the ENNReal sum of
the exact crude full-tangent cell sublevel coefficients equals `∞`, with
`hnonescape` retained. The same middleware gives a general sufficient test:
a uniform bound on `dF` at the selected bases forces this divergence.

This is an obstruction to summing the **whole-tangent envelope coefficients**.
It is not divergence of actual likelihoods, failure of the periodic model,
or a proof of the sharper physical tangent-occupancy charge. Generic N2
remains open; the periodic result shows that replacing the crude envelope is
necessary even in a concrete nonlinear witness.

Focused replay:

```sh
lake env lean Research/NoiseSelectedRectification/N2WholeTangentGramObstruction20260927.lean
lake env lean Research/NoiseSelectedRectification/N2PeriodicWholeTangentChargeObstruction20260927.lean
```

All printed declarations use only `propext`, `Classical.choice`, and
`Quot.sound`.
