# Blueprint: G2-3 posterior witness reassembly

目标：组合真实 posterior 的 rescaled BL 收敛与 Mathlib 概率测度弱拓扑接口。

前提：逐 epsilon 概率测度包装、非零 denominator limit、unit-BL numerator limits、limit-law integral identity。实际 posterior 的概率性并非待证：`P2NSRSGaussianPriorCompatibility.GaussianPriorCompatibility.residualPosteriorMeasure_isProbability` 已在 `ε > 0`、`HasCleanStratumCompatibility data` 和先验 `IsProbabilityMeasure μ` 下证明归一化。

证明链：rescaled kernel theorem → `BoundedLipschitzConverges` → `probabilityMeasure_tendsto_of_boundedLipschitzConverges`。

验收：定点 `lake env lean`；`#print axioms`；不得将条件接口宣传为 NSR-S 几何结论。

当时的接线任务：把已存在的正噪声概率性定理用于 `ProbabilityMeasure` 包装，并处理正噪声滤子之外的参数分支；这里缺少的是拓扑接口接线，不是实际 posterior 概率性的证明。一般 N1/N2 rescaled numerator/denominator limits 仍缺失；不得把包装完成误报为这些几何极限已证明。
