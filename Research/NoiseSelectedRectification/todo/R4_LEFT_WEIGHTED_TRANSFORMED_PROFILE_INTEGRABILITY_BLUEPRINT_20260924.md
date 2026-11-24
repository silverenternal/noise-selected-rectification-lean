# R4 left weighted transformed-profile integrability blueprint

Date: 2026-09-24

## Lean-facing statement

For `m n : Nat` and `α : Real`, assume `hm : 0 < m` and
`hα : 0 ≤ α`.  With the existing fixed profile

```text
leftWeightedTransformedProfile m n α u
= |u|^α * exp(-u^(2m)/(2*2^(2n))),
```

prove exactly

```text
Integrable (leftWeightedTransformedProfile m n α)
  (volume.restrict (Ioi 0)).
```

## Predecessor and proof skeleton

The predecessor is
`R4BranchAdaptedLeftWeightedHalflineMajorantAtom20260924`, which defines the
fixed profile.  On `Ioi 0`, replace `|u|` by `u`, rewrite the natural even
power as a real `rpow`, and apply Mathlib's
`integrableOn_rpow_mul_exp_neg_mul_rpow`.  The required inequalities are
`-1 < α`, obtained from `hα`, `1 ≤ 2m`, obtained from `hm`, and positivity of
`(2^(2n))⁻¹ / 2`.

## Boundary and failure gate

The theorem is restricted to `volume.restrict (Ioi 0)`.  It does not provide
any assertion outside that measure.  Removing `hα` would leave the local
integrability condition near zero unjustified by this atom.
