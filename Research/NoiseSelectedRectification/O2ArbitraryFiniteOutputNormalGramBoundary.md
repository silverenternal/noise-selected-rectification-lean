# O2-1 arbitrary finite-output normal Gram and local submersion boundary

## Certified Lean result

`P1FiniteOutputNormalGram.lean` makes the correct normal Jacobian available
for every finite-dimensional real residual space.  For a derivative

```text
A : R^d → R^m,
```

it defines the frame-free factor

```text
J_perp(A) := normDet(A*) = sqrt(det(A A*)).
```

This is a real formal identity, not a matrix shorthand: Lean proves

```text
J_perp(A)^2 = det(A ∘ A*)
```

for arbitrary fixed finite output dimension `m`.  If `A` is surjective, the
development derives (rather than assumes) that `A*` is injective, so
`J_perp(A) > 0`, `det(A A*) > 0`, and `A A*` has a strictly positive quadratic
form on every nonzero residual vector.

The same definition is specialized to nonlinear `f` as
`J_perp(DF(x))`.  Combined with the existing strict implicit-function result,
the certified local statement is: at every `C¹` submersion point, there is an
actual local product chart with first coordinate `f`, its base point maps to
`(f x, 0)`, and the pointwise normal Jacobian is positive with the displayed
`DF(x) DF(x)*` identity.  The normal image is also exactly `(ker DF(x))ᶜ`, by
the previous canonical-normal theorem.

## What this does **not** prove

It does not assert a nonlinear coarea formula, a normal-tube formula, or a
fibrewise posterior disintegration.  In particular, the local product chart
and the pointwise Jacobian have **not** been promoted to an equality between
ambient integrals and Hausdorff integrals over fibres.  Such a promotion would
need all of the following as explicit proof obligations:

1. a finite-dimensional nonlinear area/coarea theorem for `C¹`/Lipschitz
   `R^d → R^m` maps with the exact `sqrt(det(DF DF*))` factor;
2. measurable fibre/Hausdorff measures and integrability of the desired
   likelihood/prior quotient;
3. a countable locally injective normal/product atlas with measurable domains
   and overlap accounting; and
4. a tube radius and quantitative Jacobian control when a normal
   parametrization, rather than the implicit chart, is required.

The local Mathlib checked here supplies the square, ambient-dimension
preserving change-of-variables theorem used by
`P1FiniteDimensionalTubeJacobian.lean`; it does not supply a general nonlinear
coarea/area-formula or a ready-made Hausdorff-fibre disintegration API.  Those
steps remain external mathematical work and must not be encoded as axioms.

## Verification

From `docs/formal_architecture_lean4`:

```bash
lake build Research.NoiseSelectedRectification.P1FiniteOutputNormalGram
rg -n '\\b(sorry|axiom|opaque)\\b' \
  Research/NoiseSelectedRectification/P1FiniteOutputNormalGram.lean
lake env lean scripts/NSRTrustedBoundary.lean
```

The printed declarations use only Mathlib's ordinary logical/classical
foundations (`propext`, choice, quotient soundness), never `sorryAx`.
