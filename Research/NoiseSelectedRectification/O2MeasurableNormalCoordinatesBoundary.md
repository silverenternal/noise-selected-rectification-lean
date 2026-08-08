# O2-1 measurable normal coordinates: proved construction and boundary

## Implemented construction

`P1MeasurableNormalCoordinates.lean` now supplies a genuine measurable
normal-coordinate construction for a `C¹` finite-dimensional submersion,
without assuming a normal frame or selecting a minor.

At `x`, with `A = DF(x)`, it defines the frame-free operator

```text
Q(x) = A* : residual space → ambient space.
```

The module proves that `x ↦ Q(x)` is continuous.  For every fixed residual
coordinate `y`, `x ↦ Q(x)y` is continuous and Borel measurable.  In the
fixed Euclidean setting `F = R^m`, it uses the canonical
`EuclideanSpace.basisFun` residual coordinates and proves the whole labelled
family

```text
x ↦ (j ↦ Q(x)e_j),  j : Fin m,
```

is a measurable finite-product-valued map.

## Geometry proved from the derivative

For all points, including critical ones, the family spans exactly

```text
range Q(x) = (ker DF(x))ᶜ.
```

At a point satisfying the actual submersion condition
`range(DF(x)) = top`, the adjoint coordinate operator is injective.  Thus
the `m` fixed-coordinate normal vectors are linearly independent and form a
basis of the canonical normal space.  The earlier
`P1FiniteDimensionalSubmersionNormal.lean` supplies the matching positive
normal Gram factor and the local `F × ker DF(x)` product chart.

This is stronger than a design sketch: all continuity, Borel measurability,
range/spanning, and regular-point linear-independence claims above are Lean
theorems derived from `DF`, the adjoint identity, and the C¹ derivative
continuity theorem.

## Boundary kept explicit

`Q(x)e_j` is a measurable **normal coordinate basis**, not an orthonormal
normal frame.  No inverse Gram square root, Cholesky factor, polar
normalization, or least-minor selection is postulated.  Consequently this
module also does not prove compatible normal charts across a cover, a tube
radius, nonlinear coarea, or fibrewise disintegration.  A later orthonormal
version must formally establish Borel regular-point inverse-square-root (or
an equivalent deterministic pivoted QR/Gram--Schmidt construction) and keep
its degeneracy set separate.

## Verification

```bash
cd docs/formal_architecture_lean4
lake env lean Research/NoiseSelectedRectification/P1MeasurableNormalCoordinates.lean
rg -n '\\b(sorry|axiom|opaque)\\b' Research/NoiseSelectedRectification/P1MeasurableNormalCoordinates.lean
```

The printed dependencies contain no `sorryAx`.
