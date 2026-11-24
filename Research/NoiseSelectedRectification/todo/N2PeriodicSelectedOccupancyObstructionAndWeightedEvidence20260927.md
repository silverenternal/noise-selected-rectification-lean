# N2 原 selected chart 像空间重叠审计与加权替代（2026-09-27）

Lean 文件：[`N2PeriodicSelectedChartOriginOccupancyObstruction20260927.lean`](../N2PeriodicSelectedChartOriginOccupancyObstruction20260927.lean) 与 [`N2PeriodicSelectedWeightedImageOccupancy20260927.lean`](../N2PeriodicSelectedWeightedImageOccupancy20260927.lean)。在仓库根目录分别运行 `lake env lean Research/NoiseSelectedRectification/<文件名>`，两者已通过；各公开定理的 `#print axioms` 仅列出 Lean 标准的 `propext`、`Classical.choice`、`Quot.sound`。

实际周期图像结构：`periodicOriginalSelected_chart_maps_base_to_zero` 证明**原 canonical 选定局部方形 chart** 把其自身零纤维 base 送到同一个 ambient 原点。`periodicOriginalSelected_zero_mem_chartImage_of_selfOwned` 将原 base 保留在自身 disjointified allocated cell 的条件接到 `0 ∈ selectedCellChartImage n`。`periodicOriginalSelected_chartImage_occupancy_top_of_infinite_selfOwned` 随即证明：**若**这种 self-owned base 出现无限多次，则原点的实际 chart-image occupancy 为 `∞`，任何有限的逐点统一重数常数均不成立。无限 self-ownership **并未**由当前 opaque Lindelöf 枚举得到；该命题是精确条件阻碍，不是无条件反例。源 cell 的不交也不蕴涵其不同局部坐标图像不交。

无须逐点常数的替代接口：`tsum_lintegral_restrict_eq_weighted_occupancy` 对任意可测 image 族与共同可测非负密度，证明全部 image lintegral 之和 **恰等于** `∫ occupancy(x) g(x)`；即使某零测点 occupancy 无限大，该积分仍可能有限。`originalSelected_chartImage_tsum_eq_weighted_occupancy` 将等式接到原 selected allocation 的实际 chart images。`originalSelected_chartImage_tsum_le_weighted_budget` 表明，只要每个实际 image 上有共同 `C g(w)` 支配且真实加权 occupancy 积分 ≤ `B`，就有全部 image 密度总收费 ≤ `C B`。

未闭合：没有证明原 selected chart-image occupancy 的有限逐点统一常数，也没有证明它必然无限；没有得到 `∫ occupancy·g` 的所需可积预算；现有逐 cell `G_q(π(inverse_n(w)))` 随 `n` 改变，尚未转换成一个共同像空间 `g(w)`。因此这些结果不能升级为已证的完整 selected-allocation `G_q` 物理似然界。
