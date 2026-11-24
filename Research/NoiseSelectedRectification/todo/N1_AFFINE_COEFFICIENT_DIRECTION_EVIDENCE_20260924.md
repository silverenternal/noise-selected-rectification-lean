# N1 affine coefficient-direction evidence (2026-09-24)

Status: **focused serial replay passed.**

## Artifact

`N1AffineCoefficientDirectionMiddleware20260924.lean` contains:

- finite-positive ENNReal cancellation giving the exact `1 ≤ coefficient`
  criterion;
- exact zero-area and infinite-area boundary statements;
- specialization to the literal pair-owned tangent base;
- a typed countermodel to the exported continuous-floor implication;
- the named constructive affine half-principal coefficient;
- positivity, strict `< 1`, and intrinsic-density domination for that
  coefficient; and
- the correct baseWeight-integral upper bound on the same pair/cross-image.

## Focused replay

The integration owner ran:

```sh
lake env lean \
  Research/NoiseSelectedRectification/N1AffineCoefficientDirectionMiddleware20260924.lean
```

The command passed. Printed declarations depend only on `propext`,
`Classical.choice`, and `Quot.sound`.

## Claim boundary

The artifact proves a coefficient-direction obstruction and conditional
replacement middleware.  It does not prove the all-pair tangent baseWeight
bound, a posterior estimate, or any parent gate.
