# O2-1 general finite-dimensional submersion bridge

## Formalized result

`P1FiniteDimensionalSubmersionNormal.lean` proves the derivative-level
normal geometry for arbitrary finite-dimensional real inner-product spaces
`E` and `F`; therefore it applies directly to a `C¹` map
`F : R^d → R^m`.  At a point `x`, put `A = DF(x)` and define

```text
N_x := (ker A)ᶜ,
A_N := A restricted to N_x.
```

This definition does not assume a normal basis/frame.  Mathlib's adjoint
theorem is used to derive the canonical identification

```text
N_x = range(A*).
```

The Lean development then proves:

1. `A_N` is injective for every `A`;
2. its rectangular normal Gram factor is strictly positive and satisfies
   `J(A_N)^2 = det(A_N* A_N)`;
3. if `A` is surjective (the actual submersion rank condition), then `A_N`
   is surjective too, hence is the canonical normal-to-residual linear
   isomorphism; and
4. if the nonlinear map is `C¹`, Mathlib's strict implicit-function theorem
   produces an `OpenPartialHomeomorph E (F × ker A)` at `x`, whose first
   coordinate is exactly the original map and which maps `x` to `(F x, 0)`.

The Gram identity is deliberately on `A_N`, not on the ambient rectangular
map `A : E → F`: when `ker A` is nontrivial, `det(A* A)` on all of `E` is
zero, whereas `det(A_N* A_N)` is the geometrically correct nonzero normal
factor.

## Mathlib interfaces checked before formalization

- `Mathlib.Analysis.InnerProductSpace.Adjoint`:
  `LinearMap.orthogonal_ker` and
  `ContinuousLinearMap.adjoint_toLinearMap`.
- `Mathlib.Analysis.Calculus.Implicit`:
  `HasStrictFDerivAt.implicitToOpenPartialHomeomorph` and its source,
  first-coordinate, and base-point theorems.
- `P1RectangularNormalGram.lean`:
  positivity and `sqrt(det(B*B))` square identity for the existing normal
  Gram API.

## Honest remaining boundary

This is a pointwise/local finite-dimensional result, not a global measurable
normal-bundle or coarea theorem.  In particular it does not construct a
measurable choice of orthonormal frame as `x` varies, a countable compatible
atlas, a tube radius, a nonlinear Hausdorff area/coarea formula, or fibrewise
posterior disintegration.  The next rigorous layer must add a measurable
Grassmann/normal-bundle construction on a regular set and then separately
prove the needed nonlinear coarea and integrability statements.  None of
those conclusions is assumed or stored in the new Lean definitions.

## Verification

From `docs/formal_architecture_lean4`:

```bash
lake env lean Research/NoiseSelectedRectification/P1FiniteDimensionalSubmersionNormal.lean
rg -n '\\b(sorry|axiom|opaque)\\b' Research/NoiseSelectedRectification/P1FiniteDimensionalSubmersionNormal.lean
```

Every printed theorem dependency is limited to Mathlib's ordinary logical
foundations (`propext`, classical choice, quotient soundness), with no
`sorryAx`.
