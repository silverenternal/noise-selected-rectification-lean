# N2 local-Jacobian weighted-budget obstruction — 2026-09-26

## Verified statement

`N2LocalJacobianWeightedBudgetObstruction20260926.lean` gives an exact countable countermodel. Set the local constants to `C_n = 2^n` and the owner charges to `B_n = 2⁻ⁿ`, valued in `ℝ≥0∞`. Every `C_n` is finite and `∑ B_n = 2 < ∞`, while `C_n B_n = 1` for every `n`, hence `∑ C_n B_n = ∞`.

The countermodel applies to the **abstract inference** from local finiteness plus an unweighted countable owner budget to the weighted budget required by `N2VariableLocalConstantTail20260926`. It does not claim these numerical sequences arise from an actual NSR fibre skeleton, nor that no geometry-specific estimate can control the real Jacobians.

## Consequence for the Route-A P0 gate

The F-derived local area constants and the current intrinsic owner `G_q` budget cannot be composed by summability alone. A geometric producer must establish either a weighted area/Jacobian budget directly, or a quantitative relation such as `C_i B_i ≤ D_i` with a summable owner envelope `D_i`. The weighted budget is only a zero-slice tail premise. Actual off-fibre promoted cells are not covered by the local zero-slice image, so promoted-cell containment and epsilon-dependent physical likelihood domination remain separate obligations.

## Reproduction

From the repository root:

```sh
lake env lean Research/NoiseSelectedRectification/N2LocalJacobianWeightedBudgetObstruction20260926.lean
```

The final declaration reports only `propext`, `Classical.choice`, and `Quot.sound` axioms. Registration is in `lakefile.lean` and `scripts/NSRTrustedBoundary.lean`.
