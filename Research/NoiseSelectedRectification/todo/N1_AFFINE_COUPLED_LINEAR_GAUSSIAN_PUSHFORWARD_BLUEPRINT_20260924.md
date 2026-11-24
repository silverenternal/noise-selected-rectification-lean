# N1 affine coupled linear Gaussian pushforward blueprint (2026-09-24)

## Objective

Upgrade the checked scalar MGF formula to an exact measure identity. For every
`s r : ℝ`, the literal linear coordinate observable must satisfy

```text
Measure.map (fun p => s*p.1 + r*p.2) affineNormalizedCoupledMeasure
  = gaussianReal 0 ⟨s²-s*r+r²/2, nonnegative proof⟩.
```

The theorem includes the degenerate zero-variance cases.

## Proof chain

1. Define the nonnegative variance parameter
   `s²-s*r+r²/2 = (s²+(r-s)²)/2` as an `NNReal`.
2. On the checked shear product law, set

   ```text
   X(x,t)=s*x,
   Y(x,t)=(r-s)*t.
   ```

3. Use projection pushforwards and `gaussianReal_map_const_mul` to identify
   the laws of `X` and `Y`. This theorem already covers zero multipliers.
4. Use `indepFun_prod₀` and
   `gaussianReal_add_gaussianReal_of_indepFun` to identify the law of `X+Y`.
   This works for zero as well as positive component variances.
5. Prove the two component variances add exactly to the declared variance.
6. Transport the sum back through the exact shear using `Measure.map_map` and
   `s*a+r*t=s*(a+t)+(r-s)*t`.

## Boundary

No MGF uniqueness theorem is used. The result is produced directly from the
checked product measure and Mathlib's Gaussian scaling and independent-sum
pushforward theorems. It applies only to the explicit second-stage normalized
coupled law, not a live selected posterior.
