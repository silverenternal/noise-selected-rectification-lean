# N1 positive tangent Jacobian evidence (2026-09-26)

## Scope

This second-stage N1 atom turns the verified live Euclidean joint-Jacobian
factorisation into the positivity interface needed by a fixed-slice area
consumer.  It is purely pointwise and does not assert a nonlinear area,
coarea, or posterior theorem.

## Lean artifact

`P2N1JointJacobianPositiveTangent20260926.lean` registers
`tangent_normDet_pos_of_fderiv_localInverse_normDet_pos`.

Under the existing Euclidean IFT chart, local inverse germ and C1 hypotheses,
and a positive norm determinant for the actual inverse derivative, the theorem
proves positivity of the live tangent equivalence norm determinant.  The proof
rewrites the target using
`normalGram_mul_fderiv_localInverse_normDet_eq_tangent_normDet` and multiplies
the positive canonical normal Gram with the positive inverse determinant.
No Jacobian is frozen at the chart base.

## Verification

From the repository root:

```sh
lake env lean Research/NoiseSelectedRectification/P2N1JointJacobianPositiveTangent20260926.lean
```

passes with only the existing unused local-binding linter warning.  The axiom
report is `[propext, Classical.choice, Quot.sound]`; there is no `sorryAx`.

## Boundary

The result remains a local differential middleware theorem.  Positivity does
not supply the fixed-level injective area formula or the generic nonlinear
Hausdorff/coarea bridge; those remain the external N1 boundary already
recorded in the coarea ledger.
