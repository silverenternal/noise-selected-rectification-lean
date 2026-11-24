# G2-2 finite linear subclass weighted product COV audit — 2026-09-23

## Registered object

`G2_2FiniteLinearSubclassWeightedProductCOV20260923.lean` proves an exact finite-dimensional **linear** normal×tangent transport. For every continuous linear equivalence `e : E ≃L[ℝ] A × T`, it derives the positive Haar factor `linearProductHaarFactor e` from the actual pushforward of ambient Lebesgue volume, then proves

```lean
Measure.map e (volume.withDensity fun _ =>
  (linearProductHaarFactor e : ℝ≥0∞)⁻¹) = volume.prod volume
```

and its Borel restricted-cell form. It also proves the corresponding `WithLp 2` statement for `WithLp.ofLp ∘ e`.

The module specializes this result to the actual frozen NSR-S map `euclideanRankSelectedProductDerivativeEquiv data.forward hf x`, with `A = SourceNormal data x` and `T = SourceTangent data x`. Hence the global weighted pushforward and its restriction to every measurable frozen-coordinate cell are now **derived** for this specific linear map, with literal normal×tangent Lebesgue product measure and an explicit reciprocal Haar/RN constant.

## Semantic boundary

This closes only the frozen-linear measure calibration. It does not identify the derived constant with the nonlinear physical inverse-COV density on a refined cell, and does not prove the on-cell factorization required by `G2_2RefinedGlobalWeightedCOVComposition20260923`.

In particular, the local inverse `Xi`, physical Gaussian density, allocated Borel cell, normal-cylinder geometry, and slice charge remain nonlinear or geometric obligations. The result does not make a canonical child a product set, establish physical mass transport, prove a tube bound, or advance a tail estimate. G2-2 remains `in_progress`.

## Focused validation

- direct Lean compilation of the source passed;
- targeted registered Lake build and trusted-boundary import replay are recorded in the execution ledger;
- the exported theorem reports contain only `propext`, `Classical.choice`, and `Quot.sound`;
- focused `sorry`/`sorryAx` scan and `git diff --check` passed.

No global `FlowAArchitectureProofs` replay, source-boundary script, or coverage snapshot is claimed here.
