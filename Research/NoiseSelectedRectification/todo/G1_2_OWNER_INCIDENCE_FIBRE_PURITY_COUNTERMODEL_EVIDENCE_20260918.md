# Owner incidence versus fibre purity (2026-09-18)

`G1_2OwnerIncidenceFibrePurityCountermodel20260918.lean` gives a finite
two-point set model with

```text
A = {0,1},   F = {0},   S = ℝ.
```

It proves `A ⊆ S` and `A ∩ F = F`, while also proving `¬ A ⊆ F`.  Thus the
owner-stratum containment and exact zero-fibre restriction supplied by the
canonical owner-incidence bridge do not imply fibre purity of an ambient
allocated piece.  This is an exact logical countermodel to the attempted
shortcut from owner incidence to an actual zero-slice image.

Verification:

```sh
lake env lean Research/NoiseSelectedRectification/G1_2OwnerIncidenceFibrePurityCountermodel20260918.lean
```

The kernel report has no `sorryAx`; only ordinary classical/set-theoretic
axioms are listed.  Therefore G1-2/G2-1 still require an independent
allocated-to-chart purity or pointwise image witness.
