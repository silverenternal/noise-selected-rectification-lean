# R4 weighted-halfline reassembly blueprint

Date: 2026-09-24

## Exact target

For the literal weighted kernel

```text
f(y) = twoContactDistance L y ^ α * h m n L y,
```

do not add two closed midpoint halflines, which overlap at `L / 2`. Require
an already established certificate

```text
Integrable f volume
```

and prove exactly

```text
∫ y, f y = ∫ y in Iic (L / 2), f y + ∫ y in Ioi (L / 2), f y.
```

## Carrier and proof route

Use `Iic (L / 2)` and its literal complement `Ioi (L / 2)`. Establish that
their union is `univ` and that they are disjoint. The generic Mathlib
`integral_add_compl` theorem then applies to the same Lebesgue measure and to
the supplied integrable function. The midpoint belongs to the closed left
carrier only, so no singleton correction is present.

## Consumer boundary

The existing right weighted transport controls an `Ici (L / 2)` integral; it
is not an exact transport identity for the strict `Ioi (L / 2)` term in this
partition. A downstream comparison may use it only after separately proving
nonnegativity and applying restriction monotonicity. It must not rewrite the
two restricted integrals as equal.

This middleware does not establish `Integrable f volume`, a profile estimate,
display (13), a normalizer comparison, or any probability statement.

## Replay

```text
lake env lean Research/NoiseSelectedRectification/R4WeightedHalflineReassembly20260924.lean
lake build Research.NoiseSelectedRectification.R4WeightedHalflineReassembly20260924
bash scripts/check_nsr_trusted_boundary.sh
```
