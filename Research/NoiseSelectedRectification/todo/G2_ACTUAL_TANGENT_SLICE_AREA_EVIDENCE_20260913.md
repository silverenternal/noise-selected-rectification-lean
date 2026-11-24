# Actual Euclidean tangent slice: derivative and Hausdorff area closure

Source: `P2ActualTangentSliceArea.lean`.
Blueprint: `G2_ACTUAL_TANGENT_SLICE_AREA_BLUEPRINT_20260913.md`.

The new `actualZeroSlice data hclean x` is the literal map
`t ↦ Xi (WithLp.toLp 2 (p0.fst, t))`, using the actual Euclidean local
inverse and its actual base coordinate. It is not an independently chosen
parameterization.

Checked theorems:

- `fderiv_actualZeroSlice`: at every differentiable inverse-chart point,
  the true slice derivative equals `actualTangentMap`, by the chain rule
  and the derivative of the affine tangent insertion.
- `exists_owned_ball_actualZeroSlice_derivative`: clean compatibility,
  literal ownership and a stratum point produce a positive tangent ball.
  Throughout it, the actual Euclidean slice equals `inverseTangentSlice`,
  its derivative equals `actualTangentMap`, and the latter's normal Gram
  equals the existing `inverseTangentSliceMetricJacobian`.
- `exists_owned_actualZeroSlice_area_formula`: on one positive closed
  tangent ball, the exact derivative identity holds; for every measurable
  subcell, its actual slice image lies in the literal stratum and its
  Euclidean Hausdorff measure equals the integral of
  `ENNReal.ofReal (normalGramFactor (actualTangentMap ...))` against
  tangent-space Euclidean Hausdorff measure.

The final area equality is obtained from the already checked N1 theorem
`P2FixedChartAreaFormula.exists_owned_inverseTangentSlice_area_formula`.
The proof intersects its radius with the independently derived Euclidean
agreement/C1 radius, halves the positive minimum, transfers image equality,
and rewrites the exact density using local derivative equality. All chart
equivalences are derived internally using `canonicalTargetToAmbient`.
No target area identity, caller-selected chart, local C1 certificate or
tangent Jacobian identity appears among the final endpoint assumptions.

Validation from the Lake root:

```sh
lake env lean Research/NoiseSelectedRectification/P2ActualTangentSliceArea.lean > Research/NoiseSelectedRectification/todo/G2_ACTUAL_TANGENT_SLICE_AREA_CHECK_20260913.log 2>&1
```

Exit code 0. All three exported theorems report exactly
`[propext, Classical.choice, Quot.sound]`. `git diff --check` passes.

This closes the unweighted local actual-slice area interface. Weighted
measure/integral transport and assembly with the normal Gaussian rectangle
coefficient remain separate downstream nodes. This module does not redo
the inverse tangent/residual Gram ratio or Gaussian integration.
