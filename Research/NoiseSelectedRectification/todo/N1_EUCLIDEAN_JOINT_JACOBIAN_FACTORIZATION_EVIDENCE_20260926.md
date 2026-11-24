# N1 Euclidean joint-Jacobian factorization evidence (2026-09-26)

## Scope

This atom is the multiplicative, caller-facing form of the verified
pointwise Euclidean inverse-chart differential factorization. It belongs to
second-stage N1. It does not formalize the fixed-level injective area formula,
nonlinear Hausdorff/coarea disintegration, or countable posterior assembly.

## Lean artifact

`P2N1EuclideanJointJacobianFactorization20260926.lean` registers
`normalGram_mul_fderiv_localInverse_normDet_eq_tangent_normDet`.

For every target point `q` in the actual Euclidean IFT chart where the strict
local inverse agrees with the chart inverse as a germ and is `C¹`, let `B` be
the live residual derivative at the physical point `Xi q`. Lean proves

```
normalGramFactor (canonicalNormalRestriction B) * ‖D Xi q‖ₙ
  = ‖T_q‖ₙ,
```

where `T_q` is the inverse-chart tangent block promoted to the live residual
kernel equivalence. The Gram factor is evaluated at `Xi q`; no base-point
freezing occurs. The proof uses the existing quotient identity
`normDet_fderiv_localInverse_eq_inv_normalGram_mul_tangent`, positivity of the
canonical normal Gram, and field cancellation.

## Verification

From the repository root:

```sh
lake env lean Research/NoiseSelectedRectification/P2N1EuclideanJointJacobianFactorization20260926.lean
```

passes with only an unused local-binding linter warning. The declaration's
axiom report is `[propext, Classical.choice, Quot.sound]` (no `sorryAx`).
The module is registered in `lakefile.lean` and imported by
`scripts/NSRTrustedBoundary.lean`.

## Boundary

This is a local differential middleware theorem. The tangent normDet still
requires the independent fixed-level metric/area formula before it can become
a Hausdorff density. The general nonlinear fixed-level coarea theorem remains
an external human-proof boundary recorded in
`P2_N1_COAREA_INSTANTIATION_LEDGER.md` and is not claimed here.
