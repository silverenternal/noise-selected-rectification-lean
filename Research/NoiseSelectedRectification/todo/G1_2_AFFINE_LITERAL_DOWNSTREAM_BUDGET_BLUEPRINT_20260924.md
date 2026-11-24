# G1-2 affine literal downstream budget: blueprint (2026-09-24)

Status: **implemented and focused replay passed; affine translated-raw scope only.**

## Human statement

Fix the already registered affine skeleton, one fixed physical centre, one
finite normal window, and the concrete pair-indexed tangent ownership.  The
exact physical mass on pair `p` is the integral of
`affineExplicitFibrewisePhysicalWeight` over the literal physical pullback
cell `affineTangentGaussianPhysicalPairCell ... p`.  Define its downstream
budget to be

```text
affineUniformNormalDeterminantConstant R
  * integral over affineJointImageTangentBase ... p of
      affineTangentGaussianEnvelope.
```

Prove that these literal objects form a
`P2UniformCellIntegralBudget.Spec (Nat × Nat)`: every mass is bounded by its
same-index budget, and the budget `tsum` is finite because the tangent
Gaussian is pointwise bounded by the literal affine closed-grid `G_q`
density on the same actual-zero-slice lift, which reassembles once into the
same zero-fibre `intrinsicMeasure`; the registered affine closed-grid budget
makes that measure finite.

## Exact predecessors

1. `lintegral_affineTangentGaussianPhysicalPairCell_le` supplies the
   same-pair physical COV bound.
2. `tsum_lintegral_tangentWeight_le_intrinsicMeasure_zeroFibre` supplies the
   same-pair, one-time intrinsic reassembly.
3. `affineTangentGaussianEnvelope_le_affineGqDensity_actualZeroSlice`
   supplies its pointwise premise without changing the tangent point.
4. `affineSheet_hasClosedGridIntrinsicGqBudget` and
   `intrinsicMeasure_zeroFibre_lt_top_of_affine_closedGridBudget` supply
   finiteness of that identical zero-fibre measure.

## Atomic proof skeleton

1. Name the exact pair mass and pair budget; keep all centre, allocation,
   nonescape, nonempty-fibre and pair parameters visible.
2. Apply the existing same-pair physical inequality to prove
   `mass ε p ≤ budget p`; `ε` is deliberately ignored because the named
   translated-raw weight itself has no noise parameter.
3. Sum the tangent terms once and compare them with the literal zero-fibre
   intrinsic measure.
4. Multiply by the finite normal constant and use the proved affine global
   `G_q` budget to rule out `∞`.
5. Construct the exact downstream `Spec` and derive its finite-head tail.

## Falsification and retirement gate

This atom must be retired as a live-posterior bridge if any proof replaces
the physical cell, centre, pair, tangent base, measure, or density.  In
particular, `affineExplicitFibrewisePhysicalWeight` is the translated-raw
affine law and is not definitionally
`affineAlignedPhysicalWeight`, the selected inverse-COV density, or a
normalized posterior.  The noise argument in the generic downstream API is
therefore inert here.  The theorem establishes the literal affine
translated-raw budget implication only; it cannot promote generic G1-2 or
any posterior row.
