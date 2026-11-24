# 周期显式 Plane atlas 对强两项判据的实例化

目标是在真实 Gaussian-prior evidence 上调用 `N2GenericTwoTermPhysicalAllocation20260927.twoTerm_of_chartVariation_and_countableDomination`，而不把显式 Plane atlas 与 opaque canonical selected allocation 等同。

固定 `q=1`、`mu=volume`、sheet 为显式第 0 格、isolated 为其余显式格并集、cemetery 为显式 atlas 补集。sheet 差商取 `C * sheetDifferenceQuotient`，其中 `C=standardGaussianNormalizingConstant 2`；变分和可积 majorant 同乘 `C`。差商测度性、逐点极限、逐点上界、majorant 可积性分别由 `N2PeriodicExplicitSheetSecondOrderAtoms20260927` 的现成证明给出；积分变分因法向三次项的奇性为零。

isolated 格取 `isolatedScaledCellMass`、`isolatedSecondOrderCoefficient` 和 `isolatedAggregateMajorant`。逐格极限、统一 Gaussian 可求和预算及并集积分等于逐格级数均由 `N2PeriodicExplicitIsolatedAggregateSecondOrder20260927` 提供。墓地项的 `o(ε²)` 来自 `N2PeriodicExplicitFullEvidenceSecondOrder20260927`；同文件的 `explicitFullGaussianEvidence_eq_threePieces` 给出真正的物理分割。

Lean 交付：`N2PeriodicExplicitStrongChartCriterionInstance20260927.lean` 中的 `explicitPeriodic_twoTerm_from_strongChartCriterion` 对强判据逐项实参化；`explicitPeriodic_twoTerm_exactCoefficient_from_strongChartCriterion` 化简得到 `E(ε)=L ε+A ε²+o(ε²)`，其中 `A` 是可数孤立格真实系数之和。此桥只证明**一个具体周期模型**满足类级判据；一般前向映射的 chart 构造和 canonical selected allocation 同一性仍是独立缺口。
