# G2-2 affine C1 half-radius compact sandwich blueprint (2026-09-24)

Status: `passed` after coordinated focused kernel replay.


## Human statement

Every `AffineC1AlignedFirstNormalTubeCell Q` has a same-allocation half-radius
refinement `Q'` and a compact coordinate set `K` such that

```text
selectedChart(Q') '' Q'.P.cell ⊆ K ⊆ ball(q0(Q'), Q'.inverseRadius).
```

The refinement keeps the original inverse radius and inverse-C1 certificate.
The compact set is the image, under the literal selected chart composed with
the explicit global-coordinate inverse, of the closed coordinate square at
the half radius.  Its strict containment in the old open square puts its full
image inside the retained inverse ball.

For every compatible Gaussian prior and `epsilon > 0`, the compact sandwich
then supplies coordinate Gaussian-COV integrability on the exact
`e(Q') ⁻¹' (selectedChart(Q') '' Q'.P.cell)` via the existing middleware.

## Atomic proof skeleton

1. Invoke the checked half-radius refinement theorem and retain its exact
   `P` object, allocation equality, radius equality, and cell inclusion.
2. Repackage that `P` with the old inverse radius/target/C1 data; equality of
   retained allocations identifies the literal centre.
3. Let `C` be the closed global-coordinate square at `Q'.P.squareRadius` and
   `K = (selectedChart(Q') ∘ globalCoordinateInv) '' C`.
4. Prove `K` compact by continuity and compactness of `C`.
5. Embed the open half-radius chart image into `K` using closure of coordinate
   inequalities and the exact global-coordinate left inverse.
6. Use `squareRadius(Q') = squareRadius(Q)/2` to put `C` strictly inside the
   old open cell, then apply the old chart-image inverse-ball containment.
7. Invoke
   `integrableOn_coordinateGaussianCOV_of_compactContainment` on the returned
   `Q'`, `K`, and the two literal inclusions.

## Failure gate

The theorem must return the compact `K`; an internal compactness argument is
not enough evidence for downstream composition.  It must not replace the
selected chart, derivative equivalence, local inverse, physical cell, centre,
or inverse ball.  The result closes coordinate integrability only; global
measurability of the fallback-defined live product density remains separate.
