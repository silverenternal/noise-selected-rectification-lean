# G2-3 posterior witness reassembly audit (2026-09-13)

## Scope
审计现有 rescaled posterior kernel 与 unit-BL topology 接口能否组合成更强的、仍诚实的结论。

## 已核验接口
1. `residualPosteriorMeasure_boundedLipschitzConverges_of_rescaled_limits` (`P2NSRSRescaledPosteriorKernel.lean`)：若 denominator 在 `𝓝[>] 0` 趋于非零常数、每个 unit-BL test 的 rescaled numerator 有极限、且 `limitLaw` 的积分等于 numerator/denominator，则真实 finite-noise `withDensity` posterior measure 满足项目定义的 `BoundedLipschitzConverges`。
2. `probabilityMeasure_tendsto_of_boundedLipschitzConverges` 与 `probabilityMeasure_tendsto_iff_boundedLipschitzConverges` (`P2BoundedLipschitzWeakTopology.lean`)：在显式 ProbabilityMeasure 值域和 Borel/PseudoMetric 假设下，unit-BL 收敛等价于 Mathlib 弱概率测度拓扑收敛。

## 可组合结论（条件接口）
将 1 的输出送入 2，可得条件性弱收敛。`P2NSRSGaussianPriorCompatibility.GaussianPriorCompatibility.residualPosteriorMeasure_isProbability` 已在 `ε > 0`、`HasCleanStratumCompatibility data`、`IsProbabilityMeasure μ` 下证明实际 posterior 是概率测度；无需另证其归一化。把该定理接入 `ProbabilityMeasure` 值域并处理非正参数分支，是当时待完成的拓扑包装接线。该组合仍以 1 中的全部 rescaled limits 与 limit-law identity 为前提，不产生任何几何极限或 `G_q` budget 结论。

## 当前 blocker
- 历史接线缺口是 `ProbabilityMeasure` 参数化，而非概率性未知：同一源文件已有 `integral_residualPosteriorWeight_eq_one`、`residualPosteriorMeasure_univ` 和 `residualPosteriorMeasure_isProbability`。原文“现有 denominator positivity 只证明归一化常数非零”遗漏了这些实际归一化定理，现予纠正。
- N1/N2 仍未提供 numerator limit、全局 physical allocation、或 denominator limit，故不能实例化该条件组合为一般 NSR-S 定理。
- 因此 G2-3 总 gate 维持 `in_progress`，本审计不升级状态。

## Trusted boundary
仅引用已构建接口；未引入公理、`sorryAx` 或外部文献结论。包装接线应直接复用上述正噪声概率性定理；一般几何 rescaled limits 仍须独立证明。

## 后续已实现的接线

`P2ActualResidualProbabilityLaw.lean` 现已将实际正噪声 residual posterior
封装为 `ProbabilityMeasure`，非正参数回退 prior，并把已有周期 witness
BL 极限实例化为弱拓扑 `Tendsto`。见
`todo/G2_ACTUAL_RESIDUAL_WEAK_LAW_EVIDENCE_20260913.md`。一般 NSR-S
numerator/denominator 的 rescaled 极限仍须 N1/N2 证明。
