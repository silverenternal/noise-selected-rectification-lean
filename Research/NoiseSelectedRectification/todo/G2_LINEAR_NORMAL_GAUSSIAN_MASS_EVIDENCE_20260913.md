# Rectangular Gaussian mass and the actual reciprocal normal Gram

Status: **proved exact linear normal Gaussian mass**, with an actual NSR-S
field endpoint. The full rectangle's nonlinear joint Jacobian remains a
separate identification problem.

Source: `P2LinearNormalGaussianMass.lean`.
Blueprint: `todo/G2_LINEAR_NORMAL_GAUSSIAN_MASS_BLUEPRINT_20260913.md`.
Log: `todo/G2_LINEAR_NORMAL_GAUSSIAN_MASS_CHECK_20260913.log`.

## Exact results

`integral_gaussian_injective` proves for an injective continuous linear map
`A : U →L[ℝ] V`, with finite-dimensional real inner-product source:

```text
∫ u, exp(-‖A u‖² / 2) = (2π)^(dim(U)/2) / normalGramFactor A.
```

The codomain can be rectangular; no determinant formula or integral value
is a hypothesis. `integrable_gaussian_injective` also proves integrability.

`integral_linearNormalLikelihood` specializes the formula to the actual
project function from `P2NSRSCompactNormalDCT`:

```text
∫ u : submersionNormalSpace data.forward x,
    linearNormalLikelihood data x u
  = (2π)^(data.normalRank x / 2) / data.normalGram x.
```

`integrable_linearNormalLikelihood` proves integrability of that same
function. The restriction's injectivity, its dimension, and its normal Gram
are derived from the actual derivative. No clean-stratum, full-output-rank,
supplied normal frame, or Gaussian-mass premise is needed for this linear
identity. The result includes rank-deficient and zero-rank points with the
project's existing normal-space convention.

## Coordinate independence and proof

For a square injective operator, Mathlib's exact Haar pushforward formula
`Measure.map_linearMap_addHaar_eq_smul_addHaar` transforms the integral by the
inverse absolute determinant. `GaussianFourier.integral_rexp_neg_mul_sq_norm`
then evaluates the standard Gaussian mass. The equality between absolute
determinant and normalGramFactor is the existing square calibration.

For a rectangular `A`, injectivity gives an orthonormal basis of its actual
range indexed by the source dimension. A temporary isometry from this range
to `U` turns the range restriction into an injective square operator `S`.
It preserves `‖A u‖`, and `LinearMap.normDet_codRestrict`, isometry normDet
one, and `normDet_comp_of_finrank_eq` prove `normalGramFactor S =
normalGramFactor A`. Hence the coordinate choice disappears completely from
the final statement.

Integrability is obtained with `Integrable.of_integral_ne_zero`: the verified
change-of-measure identity computes a strictly positive integral. Since Lean
sets a nonintegrable Bochner integral to zero, this proves integrability;
there is no supplied integrability assumption or circular Gaussian value.

## Verification and remaining boundary

From the repository root:

```text
lake env lean Research/NoiseSelectedRectification/P2LinearNormalGaussianMass.lean
```

Exit code: 0. Five transitive axiom inspections, including both actual
NSR-S endpoints, report only `propext`, `Classical.choice`, and `Quot.sound`.
No `sorryAx` or extra axiom occurs. `git diff --check` passes.

The actual full-rectangle limit uses the residual derivative in its inverse
chart's frozen normal coordinates. The generic rectangular formula applies
once that precise linear map is shown injective, but substituting
`data.normalGram` for its Gram still requires the chart's normal/tangent
Jacobian comparison. This file does not identify those two maps by fiat,
rewrite the entire `actualRectangleLimit`, or prove nonlinear coarea/global
cell budgets. It also does not duplicate the separate positivity proof for
the actual rectangle limit.
