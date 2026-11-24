# N1 affine explicit first-coordinate Gaussian marginal evidence (2026-09-24)

## Artifact

Lean module:

```text
Research/NoiseSelectedRectification/N1AffineExplicitFirstCoordinateGaussianMarginal20260924.lean
```

Blueprint and semantic audit:

```text
Research/NoiseSelectedRectification/todo/N1_AFFINE_EXPLICIT_FIRST_COORDINATE_GAUSSIAN_MARGINAL_BLUEPRINT_20260924.md
Research/NoiseSelectedRectification/todo/N1_AFFINE_EXPLICIT_FIRST_COORDINATE_GAUSSIAN_MARGINAL_SEMANTIC_AUDIT_20260924.md
```

## Kernel-checked declarations

1. `affineCoupledDensity_eq_firstGaussian_mul_rateTwo`: exact pointwise
   completion of the square.
2. `lintegral_affineRateTwoGaussianDensity_eq_sqrt_pi_div_two`: exact
   rate-two Gaussian mass.
3. `lintegral_affineCoupledDensity_fixed_first`: exact fixed-first-coordinate
   fibre integral.
4. `affineFirstCoordinateGaussianDensity_eq_standard`: identification with
   `(2*pi)^(-1/2) exp(-a²/2)`.
5. `lintegral_affineExplicitFirstCoordinateEvent_eq_coordinate`: exact
   same-chart restricted physical/coordinate COV for arbitrary Borel `S`.
6. `affineExplicitNormalizedPhysicalMeasure_firstCoordinateEvent`: exact
   arbitrary-Borel marginal formula.
7. `affineExplicitNormalizedPhysicalMeasure_fullCylinder_eq_gaussian`: exact
   finite-radius cylinder probability.

## Focused verification

With the shared Lean lane reserved for this module, the command

```text
lake env lean Research/NoiseSelectedRectification/N1AffineExplicitFirstCoordinateGaussianMarginal20260924.lean
```

completed with exit code `0`.  The six exported `#print axioms` checks each
reported exactly

```text
[propext, Classical.choice, Quot.sound]
```

There is no `sorryAx`.  The replay covers the completion-of-square atom, the
fixed-first-coordinate Gaussian integral, the conventional standard-normal
coefficient, arbitrary-Borel same-chart COV, the normalized marginal formula,
and the exact finite-radius cylinder specialization.

The module is registered in the main target and transitive trust registry.
The aggregate build completed 9,991 jobs; the trusted source scan passed, and
the transitive audit checked 16,307 VPSP declarations.
