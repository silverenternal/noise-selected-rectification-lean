# N1 explicit Gaussian intrinsic lower-bound blueprint (2026-09-24)

## Target

Turn the checked normalized cylinder inequality into an explicit, nonzero
lower bound on the same zero-fibre intrinsic charge.

## Algebraic chain

For the same `qPhysical`, allocation, centre-bearing chart and intrinsic
measure, the registered theorem gives

```text
GaussianMass([-R,R]) <= (C_R * intrinsicCharge) / ofReal pi.
```

Because `ofReal pi` is nonzero and finite:

```text
ofReal pi * GaussianMass([-R,R]) <= C_R * intrinsicCharge.
```

When `0 < R`, `C_R = ofReal (2*R)` is nonzero and finite, hence:

```text
(ofReal pi * GaussianMass([-R,R])) / C_R <= intrinsicCharge.
```

At `R=1` the numerator is strictly positive and `C_1` is finite, giving one
explicit strictly positive scalar below every indexed affine intrinsic charge.

## Proof discipline

All cancellation is performed with the typed `ENNReal.le_div_iff_mul_le` and
`ENNReal.div_le_iff` lemmas and explicit zero/top side conditions. No field
automation or implicit coercion is used.
