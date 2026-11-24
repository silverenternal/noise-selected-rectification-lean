# N1 affine coupled joint MGF blueprint (2026-09-24)

## Objective

Package the full centred Gaussian structure of the exact second-stage coupled
coordinate law in one reusable scalar theorem. For every `s r u : ℝ`, prove

```text
mgf (fun p => s*p.1 + r*p.2) affineNormalizedCoupledMeasure u
  = exp (((s^2 + (r-s)^2) * u^2) / 4).
```

Equivalently, the covariance quadratic form is

```text
s^2 + (r-s)^2
  = 2*s^2 - 2*s*r + r^2,
```

and the variance is half this expression,
`s^2-s*r+r^2/2`, corresponding to covariance matrix
`[[1,-1/2],[-1/2,1/2]]`.

## Proof chain

1. Use the checked shear pushforward `(a,t) ↦ (x,t)=(a+t,t)`.
2. On the product law, use `indepFun_prod₀` and `IndepFun.mgf_add'` for
   `s*x` and `(r-s)*t`.
3. Reduce each scaled projection MGF with `mgf_const_mul`, projection
   pushforward, and `mgf_id_gaussianReal` at variance `1/2`.
4. Combine the exponentials exactly and transport the scalar observable back
   through the shear using `mgf_map`.

## Boundary

The producer is the already checked joint shear product law, not the two
marginals. The result concerns only `affineNormalizedCoupledMeasure`; it is
not a live selected posterior or a conditional-distribution theorem.
