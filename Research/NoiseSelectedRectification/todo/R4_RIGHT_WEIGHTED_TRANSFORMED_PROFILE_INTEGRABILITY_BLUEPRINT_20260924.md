# R4 right weighted transformed-profile integrability blueprint

Date: 2026-09-24

## Lean-facing statement

For `m n : Nat` and `α : Real`, assume `hn : 0 < n` and `hα : 0 ≤ α`.
Define

```text
rightWeightedTransformedProfile m n α v
= |v|^α * exp(-v^(2n)/(2*2^(2m))).
```

Prove exactly

```text
Integrable (rightWeightedTransformedProfile m n α)
  (volume.restrict (Ioi 0)).
```

## Proof skeleton and exact hypotheses

On `Ioi 0`, replace `|v|` by `v`, rewrite the natural even power as a real
`rpow`, and apply Mathlib's `integrableOn_rpow_mul_exp_neg_mul_rpow`.  Its
three conditions follow from `-1 < α`, `1 ≤ 2n`, and positivity of
`(2^(2m))⁻¹ / 2`.

Only `n` controls the decaying power.  The parameter `m` occurs solely in a
positive denominator and is unrestricted; this atom must not assume `0 < m`.

## Boundary

The theorem is only a positive-ray Lebesgue integrability statement.  It
does not prove a weighted change of variables, a full-line integral, a
moment bound, or display (13).
