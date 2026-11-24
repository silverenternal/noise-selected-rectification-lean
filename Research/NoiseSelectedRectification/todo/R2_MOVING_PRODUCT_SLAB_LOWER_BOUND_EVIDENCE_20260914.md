# R2 moving product-slab lower bound

Status: `passed` (local finite-noise lower-bound atom).

Module: `R2MovingProductSlabLowerBound.lean`.

For every literal clean-stratum point with a compatible Gaussian prior, the
module proves that there are `s > 0` and `c > 0` such that, for every
`0 < epsilon <= s`, the actual compatible-prior likelihood mass of the
literal nonlinear image of

```text
closedBall(normal-base, epsilon) x closedBall(tangent-base, s)
```

is at least

```text
c * epsilon ^ normalRank(x).
```

The proof uses the same moving slab on both sides of the local COV identity.
It proves the `WithLp` COV preimage is exactly the raw product-coordinate
preimage used by the product-volume theorem, retains the live determinant and
prior density until their proved positive floor is applied, and then uses the
normal-coordinate Gaussian likelihood floor.

Validation:

```text
lake env lean Research/NoiseSelectedRectification/R2MovingProductSlabLowerBound.lean
```

Trusted-boundary output for the final theorem contains only `propext`,
`Classical.choice`, and `Quot.sound`.

Scope: this is a one-point local physical-image lower bound.  It does not
provide a uniform family of cells, a global allocation, an upper bound, or a
general NSR-S posterior-selection theorem.
