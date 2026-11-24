# R7 scalar square Gaussian coordinate audit — 2026-09-23

## Registered scope

`R7ScalarSquareGaussianCoordinate20260923.lean` proves a literal one-dimensional
change of variables on the **positive** branch:

```text
∫_{x > 0} h(x²) dx = ∫_{t > 0} (2 √t)⁻¹ h(t) dt.
```

The proof invokes Mathlib's kernel-checked `integral_comp_rpow_Ioi` for the
map `x ↦ x²`, and verifies pointwise that its derivative factor cancels with
`(2 √(x²))⁻¹` when `x > 0`. It does not use an unweighted square-map
transport.

For the concrete scalar Gaussian, the module derives the exact positive
square-coordinate mass

```text
∫_{t > 0} (2 √t)⁻¹ exp(-b t) dt = √(π / b) / 2
```

for `0 < b`, and separately proves the equal negative-branch Gaussian mass.
The latter is a reflection identity of scalar integrals, not a collapse of
branch labels.

## Boundary

This is an integral-level, one-dimensional branch calculation. It does not
construct a whole-line pushforward measure under a sign-tagged map; it does
not prove a map-measure equality for `(x,y) ↦ ((x², sign x),y)`; it does not
control the `sign 0 = 0` branch as a measure statement; and it does not carry
normal-coordinate Jacobians, an R7 likelihood, a physical posterior/candidate
pair, common-measure probability normalization, or a raw-L1/tail identity.

It therefore supplies the scalar `1/(2√t)` contribution needed by a future
branch-aware joint-law construction only. It does not instantiate
`R7SquareSignJointLawTransport20260923`, prove physical TV convergence, or
change R7 from `priority_unverified`.

## Verification

```sh
lake env lean Research/NoiseSelectedRectification/R7ScalarSquareGaussianCoordinate20260923.lean
lake build Research.NoiseSelectedRectification.R7ScalarSquareGaussianCoordinate20260923
rg -n '\\bsorry\\b|sorryAx' Research/NoiseSelectedRectification/R7ScalarSquareGaussianCoordinate20260923.lean
```

Focused compilation and the registered target build passed on 2026-09-23.
The five printed theorem axiom reports list only `propext`, `Classical.choice`,
and `Quot.sound`; the focused `sorry` scan is empty. No global replay is
asserted by this audit.
