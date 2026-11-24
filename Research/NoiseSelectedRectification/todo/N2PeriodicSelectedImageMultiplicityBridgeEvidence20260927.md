# N2 原 selected chart-image 积分与重叠桥接证据（2026-09-27）

Lean 源文件：[`N2PeriodicSelectedImageMultiplicityBridge20260927.lean`](../N2PeriodicSelectedImageMultiplicityBridge20260927.lean)。验证命令：在仓库根目录运行 `lake env lean Research/NoiseSelectedRectification/N2PeriodicSelectedImageMultiplicityBridge20260927.lean`；六个 `#print axioms` 仅报告 `propext`、`Classical.choice`、`Quot.sound`。新文件未使用 `sorry`、自设公理或未证明实例；需由主台账维护者登记为 Lake target 后再跑全量构建。

已证内容与精确前提：

1. `tsum_lintegral_restrict_le_of_pointwise_multiplicity`：对可测集合族 `I n`、可测非负密度 `g`，若每个像点的 ENNReal 占用数 `∑' n, 1_{I n}(x) ≤ M`，则 `∑' n ∫⁻_{I n} g ≤ M ∫⁻ g`。这是积分恒等/单调性结果；它**不提供** `M`。
2. `tsum_selected_image_density_le_of_multiplicity`：再给定逐像点支配 `f n x ≤ C g x`（仅需在 `I n` 内成立），便得 `∑' n ∫⁻_{I n} f n ≤ (C M)∫⁻g`。
3. `originalSelected_chartImage_tsum_le_of_multiplicity`：将上一条实例化到**原 canonical selected allocation 的实际 `selectedCellChartImage`**。其 `hocc` 和共同 `g(w)` 支配 `hdom` 仍是显式前提。原源 cell 不交不能自动推出不同局部坐标 chart image 不交。
4. `originalSelectedSheet_image_eq_union_earlier_projectedOwners`：对固定原 selected cell `n`，须提供其实际中心是 `pairToPlane (s₀,0)`。利用原分配 owner-transfer 定理，证明整个实际 chart image 恰为按 `k ≤ n` 且 sheet-labelled 的水平投影 owner pieces 的并。
5. `originalSelectedSheet_image_lintegral_le_earlierOwner_tsum`：同一 sheet-centre 前提下，对任意 ENNReal 像密度，实际 chart image 的 lintegral ≤ 上述真实 earlier-owner pieces 的积分和。右侧可能重复计费；没有有限性结论。
6. `originalSelectedSheet_image_tsum_le_projectedOwner_doubleTsum`：对任意由**确实 sheet-centred** 的原 selected indices 组成的子集及其中心证书，逐 cell 结果可数重组为 `(n,k)` 三角积分和。孤立标签不被当成 sheet 中心。

尚未闭合：真实周期 selected chart images 的统一有限 occupancy `M`；把点态 `G_q` 在实际 inverse 的水平投影处的值转成**同一个像空间** `g(w)` 且具有可积分 owner 预算；以及三角 `(n,k)` 收费的纤维重叠控制。`originalSelectedSheet_jacobian_gaussian_le_four_Gq_of_radius` 的右侧是 `G_q(π(inverse_n(w)))`，随 `n` 的逆映射改变，不能直接作为第 3 条的共同 `g(w)`。以上结果不宣称完整 selected-allocation 物理 `G_q` 似然上界。
