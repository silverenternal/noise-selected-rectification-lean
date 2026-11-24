# N1 affine coupled joint MGF evidence (2026-09-24)

## Artifacts

```text
Research/NoiseSelectedRectification/N1AffineCoupledJointMGF20260924.lean
Research/NoiseSelectedRectification/todo/N1_AFFINE_COUPLED_JOINT_MGF_BLUEPRINT_20260924.md
Research/NoiseSelectedRectification/todo/N1_AFFINE_COUPLED_JOINT_MGF_SEMANTIC_AUDIT_20260924.md
```

## Kernel-checked declarations

1. `mgf_linear_halfGaussianProd` computes the MGF of
   `s*x+(r-s)*t` under the exact product of two `N(0,1/2)` laws.
2. `mgf_affineNormalizedCoupled_linear` transports that result through the
   checked shear and proves, for every `s r u : ℝ`,

   ```text
   mgf (fun p => s*p.1 + r*p.2) affineNormalizedCoupledMeasure u
     = exp (((s^2 + (r-s)^2) * u^2) / 4).
   ```

3. `affineCoupled_covarianceQuadraticForm` checks the exact expansion

   ```text
   s^2 + (r-s)^2 = 2*s^2 - 2*s*r + r^2.
   ```

## Focused verification

The root agent serially ran

```text
lake env lean \
  Research/NoiseSelectedRectification/N1AffineCoupledJointMGF20260924.lean
```

and it completed with exit code `0`. All three exported `#print axioms`
checks reported exactly

```text
[propext, Classical.choice, Quot.sound]
```

with no `sorryAx`.

## Mathematical interpretation

The MGF has the centred-Gaussian form `exp(Var*u^2/2)` with

```text
Var(s*a+r*t) = s^2 - s*r + r^2/2.
```

Thus one scalar theorem packages the full covariance matrix

```text
[[1, -1/2],
 [-1/2, 1/2]].
```

The source of this result is the exact joint shear product law, not a claim
of independence from separate marginals.

## Scope

The theorem concerns only the explicit normalized second-stage coupled law.
It does not state a conditional Gaussian theorem and does not identify a live
selected posterior. Registration and aggregate replay remain pending in the
root workflow.
## Registered aggregate replay

Registered and replayed in the 10,012-job build.  Status:
`passed_scoped; registered`.
