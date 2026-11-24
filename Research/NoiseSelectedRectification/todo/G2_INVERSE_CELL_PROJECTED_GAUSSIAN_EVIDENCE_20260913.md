# Actual inverse-cell projected Gaussian evidence

Blueprint: `todo/G2_INVERSE_CELL_PROJECTED_GAUSSIAN_BLUEPRINT_20260913.md`.
Source: `P2NSRSInverseCellProjectedGaussian.lean`.
Check log: `todo/G2_INVERSE_CELL_PROJECTED_GAUSSIAN_CHECK_20260913.log`.

## Kernel-checked progress

Let `P` be orthogonal projection onto `range DF(x)`, `Xi` the actual local
inverse, `e=DΦ(x)` the fixed product derivative equivalence, and `C` a compact
coordinate cell contained in the actual chart target. Assume the existing
inverse/chart agreement and C1 certificates on C.

1. `norm_projectedCoordinate_le_residual` proves
   `‖q.fst-P(target)‖ ≤ ‖F(Xi(q))-target‖` directly from the IFT inverse
   identity and orthogonal projection contractivity.
2. `residualGaussianLikelihood_le_projectedGaussian` proves, for epsilon>0,
   `L_epsilon(Xi(q)) ≤ exp(-‖q.fst-P(target)‖²/(2 epsilon²))`.
3. `exists_uniform_physicalCellMass_le_projectedGaussianIntegral` combines
   this bound with the actual same-cell Gaussian-prior COV. It derives
   `M≥0` independent of epsilon from continuity of
   `|det D(Xi∘e)(w)| c_d gaussianWeight(Xi(e(w)))` on compact `e⁻¹(C)`, and proves

   ```text
   integral_(Xi(C)) L_epsilon dmu
     ≤ M integral_(e^-1(C)) exp(-norm((e w).fst-P(target))^2/(2 epsilon^2)) dw.
   ```

Neither a cell-mass budget nor an energy-barrier inequality is assumed. In
particular, the straight-normal Taylor lemma from
`P2NSRSResidualCoordinateComparison` is not substituted at the nonlinear
point Xi(q); its argument x+u is different. The exact coordinate projection
identity supplies the correct nonlinear estimate.

## Exact remaining local epsilon-power calculation

This is a mathematical derivation for the next Lean step, not a claim that
the following composite estimate has already been kernel checked.

Write `A=range DF(x)`, `T=ker D(P∘F)(x)`, `r=finrank A`, and
`e_raw=WithLp.ofLp∘e`. The pushforward `(e_raw)_*volume` is an additive Haar
measure on A×T, so Haar uniqueness gives a finite positive scalar h with
`(e_raw)_*volume = h (volume_A × volume_T)`.
Let `T_C` be the tangent projection of `WithLp.ofLp(C)`. It is compact and
has finite volume. Nonnegativity and product containment give

```text
integral_(e^-1(C)) exp(-norm((e w).fst-P(target))^2/(2 epsilon^2)) dw
 ≤ h volume_T(T_C)
      integral_A exp(-norm(a-P(target))^2/(2 epsilon^2)) da
 = h volume_T(T_C) epsilon^r integral_A exp(-norm(v)^2/2) dv.
```

Thus `K_C=M h volume_T(T_C) integral_A exp(-norm(v)^2/2) dv` is finite,
noise-independent and proves a local `K_C epsilon^r` bound once this
Haar/Fubini/scaling chain is formalized. No inverse block factorisation is
needed to establish existence of a local constant. The inverse-volume and
normal-Gram formulae become necessary when comparing these local constants
against the *intrinsic* `G_q` budget over all cells.

Concrete existing APIs for the chain:

- `ContinuousLinearEquiv.isAddHaarMeasure_map` and
  `Measure.isAddLeftInvariant_eq_smul` for the linear pushforward scalar.
- `MeasurableEmbedding.setIntegral_map` for the coordinate image.
- `Measure.volume_eq_prod`, `setIntegral_prod_mul`, and
  `integral_sub_right_eq_self` for the cylinder and translated Gaussian.
- `Measure.integral_comp_inv_smul_of_nonneg` for exact epsilon^r scaling.
- `P2NSRSNormalGaussianIntegrability.integrable_realGaussian_norm` for
  finiteness of the fixed Gaussian integral (or Mathlib's
  `integral_rexp_neg_mul_sq_norm` for its explicit value).

The exponent supplied here is rank DF(x). Any identification with a selected
stratum's codimension must consume the project's clean-stratum rank
certificate. No global cell summability, uniform cross-cell constant, or
intrinsic `G_q` comparison has been established by this local estimate.

## Validation

From repository root, `lake env lean` on the source succeeds with exit 0.
All three theorem axioms are exactly `propext`, `Classical.choice`, and
`Quot.sound`. There are no warnings or sorry axioms in the successful check.
