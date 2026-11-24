# N1 affine coupled cross-covariance evidence (2026-09-24)

## Artifacts

```text
Research/NoiseSelectedRectification/N1AffineCoupledCrossCovariance20260924.lean
Research/NoiseSelectedRectification/todo/N1_AFFINE_COUPLED_CROSS_COVARIANCE_BLUEPRINT_20260924.md
Research/NoiseSelectedRectification/todo/N1_AFFINE_COUPLED_CROSS_COVARIANCE_SEMANTIC_AUDIT_20260924.md
```

## Kernel-checked content

1. `memLp_two_affineCoordinateA`: the literal first coordinate belongs to
   `L²` under `affineNormalizedCoupledMeasure`.
2. `memLp_two_affineCoordinateT`: the literal second coordinate belongs to
   `L²` under the same law.
3. `integrable_affineCoordinateA_mul_affineCoordinateT`: their pointwise
   product belongs to `L¹`.
4. `covariance_affineCoordinateA_affineCoordinateT`: the exact covariance is
   `-1/2`.
5. `integral_affineCoordinateA_mul_affineCoordinateT_eq_neg_half`: the exact
   mixed second moment is `-1/2`.

The module also checks the individual `L¹` witnesses, both zero means, and
the product-law covariance middleware used by the endpoints.

## Focused verification

The root agent serially ran

```text
lake env lean \
  Research/NoiseSelectedRectification/N1AffineCoupledCrossCovariance20260924.lean
```

and it completed with exit code `0`. All five exported `#print axioms` checks
reported exactly

```text
[propext, Classical.choice, Quot.sound]
```

with no `sorryAx`.

## Mathematical consequence

The exact covariance matrix entries now checked for the literal coupled
coordinates are

```text
Var(a) = 1,
Var(t) = 1/2,
Cov(a,t) = -1/2,
```

where the first two diagonal values are supplied by the registered marginal
laws and the off-diagonal value by this module. The mixed moment equals the
covariance because both means are separately proved zero.

## Scope

The result applies only to the second-stage explicit normalized coupled law.
It does not identify a live selected posterior. Registration and aggregate
trusted-boundary replay remain the root workflow's next gates.
## Registered aggregate replay

Registered and replayed in the 10,012-job build.  Status:
`passed_scoped; registered`.
