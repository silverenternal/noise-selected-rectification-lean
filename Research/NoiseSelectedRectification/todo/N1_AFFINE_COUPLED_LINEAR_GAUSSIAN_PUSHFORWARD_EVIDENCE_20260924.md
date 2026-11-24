# N1 affine coupled linear Gaussian pushforward evidence (2026-09-24)

## Artifacts

```text
Research/NoiseSelectedRectification/N1AffineCoupledLinearGaussianPushforward20260924.lean
Research/NoiseSelectedRectification/todo/N1_AFFINE_COUPLED_LINEAR_GAUSSIAN_PUSHFORWARD_BLUEPRINT_20260924.md
Research/NoiseSelectedRectification/todo/N1_AFFINE_COUPLED_LINEAR_GAUSSIAN_PUSHFORWARD_SEMANTIC_AUDIT_20260924.md
```

## Kernel-checked declarations

1. `scaledVariances_add_eq_affineLinearVariance` proves the exact NNReal
   identity

   ```text
   s²/2 + (r-s)²/2 = s²-s*r+r²/2.
   ```

2. `map_linear_halfGaussianProd` proves the exact Gaussian pushforward for
   the corresponding linear combination on the shear product law.
3. `map_affineNormalizedCoupled_linear_eq_gaussianReal` proves, for all
   `s r : ℝ`,

   ```text
   Measure.map (fun p => s*p.1+r*p.2) affineNormalizedCoupledMeasure
     = gaussianReal 0 (affineLinearVariance s r).
   ```

4. `affineLinearVariance_eq_zero_iff` proves that the variance vanishes
   exactly when `s=0` and `r=0`.

## Focused verification

The root agent serially ran

```text
lake env lean \
  Research/NoiseSelectedRectification/N1AffineCoupledLinearGaussianPushforward20260924.lean
```

and it completed with exit code `0`. All four exported `#print axioms` checks
reported exactly

```text
[propext, Classical.choice, Quot.sound]
```

with no `sorryAx`.

## Degenerate branch

The proof never divides by the variance. It uses
`gaussianReal_map_const_mul` and the independent Gaussian sum theorem, both
of which include zero multipliers and zero variances. Consequently the
measure identity also covers `s=r=0`, where the target is
`gaussianReal 0 0`, hence the Dirac law at zero.

## Scope

This is a direct measure-level theorem produced from the checked shear product
law. It does not rely on MGF uniqueness and does not identify a live selected
posterior. Registration and aggregate replay remain pending in the root
workflow.
## Registered aggregate replay

Registered and replayed in the 10,012-job build.  Status:
`passed_scoped; registered`.
