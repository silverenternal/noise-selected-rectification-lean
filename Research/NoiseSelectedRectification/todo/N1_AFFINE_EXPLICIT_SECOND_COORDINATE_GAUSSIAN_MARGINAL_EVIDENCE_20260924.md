# N1 affine explicit second-coordinate Gaussian marginal evidence (2026-09-24)

## Artifacts

Lean module:

```text
Research/NoiseSelectedRectification/N1AffineExplicitSecondCoordinateGaussianMarginal20260924.lean
```

Blueprint and semantic audit:

```text
Research/NoiseSelectedRectification/todo/N1_AFFINE_EXPLICIT_SECOND_COORDINATE_GAUSSIAN_MARGINAL_BLUEPRINT_20260924.md
Research/NoiseSelectedRectification/todo/N1_AFFINE_EXPLICIT_SECOND_COORDINATE_GAUSSIAN_MARGINAL_SEMANTIC_AUDIT_20260924.md
```

## Kernel-checked declarations

1. `affineSecondCoordinateGaussianDensity_eq_gaussianPDF`: the normalized
   fixed-second-coordinate density is exactly Mathlib's
   `gaussianPDF 0 (1/2)`.
2. `affineNormalizedCoupledMeasure_secondCoordinateEvent`: every Borel event
   `univ ×ˢ S` has the exact one-dimensional Gaussian mass.
3. `affineExplicitNormalizedPhysicalMeasure_secondCoordinateEvent`: the same
   formula holds on the literal physical chart preimage.
4. `map_affineExplicitSecondCoordinate_eq_gaussianReal`: the full pushforward
   law is exactly `gaussianReal 0 (1/2)`.
5. `integral_affineExplicitSecondCoordinate_eq_zero`: the exact mean is zero.
6. `variance_affineExplicitSecondCoordinate_eq_half`: the exact variance is
   `1/2`.

## Focused verification

The root agent serially ran

```text
lake env lean \
  Research/NoiseSelectedRectification/N1AffineExplicitSecondCoordinateGaussianMarginal20260924.lean
```

after the static proof pass. It completed with exit code `0`. All six exported
`#print axioms` checks reported exactly

```text
[propext, Classical.choice, Quot.sound]
```

and no `sorryAx` occurs.

The module is registered in `lakefile.lean` and
`scripts/NSRTrustedBoundary.lean`.  The registered build completed 9,994 jobs;
the transitive trust audit checked 16,341 VPSP declarations.  Status:
`passed_scoped; registered`.

## Scope of evidence

This evidence proves the exact `N(0,1/2)` second marginal and its first two
moments for the explicit normalized second-stage physical law. It does not
prove independence from the first coordinate, the off-diagonal covariance,
or identification with a live selected posterior. Those claims require new
kernel-checked declarations and are not inferred here.
