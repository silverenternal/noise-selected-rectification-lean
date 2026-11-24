# N2 原 canonical allocation 全部 sheet 标签的 Gq／源似然收费（2026-09-27）

Lean 源文件：[`N2PeriodicOriginalSelectedAllSheetGqSourceCharge20260927.lean`](../N2PeriodicOriginalSelectedAllSheetGqSourceCharge20260927.lean)。在仓库根目录运行 `lake env lean Research/NoiseSelectedRectification/N2PeriodicOriginalSelectedAllSheetGqSourceCharge20260927.lean`，最终通过；十项公开定理的 `#print axioms` 均仅列 `propext`、`Classical.choice`、`Quot.sound`。无 `sorry` 或自设公理。此文件是对较早 `safeFamily_le_evidence` 的真正加强，不要求选定的 least-grid index 随 allocation index 增大。

**自动中心证书。** `originalSelected_sheetLabel_has_sheetCentre` 从原 allocation 的字面 `Sum.inl ()` 标签和该 index 的实际 stratum base，构造 `s₀` 并证明其原中心恰为 `pairToPlane(s₀,0)`。没有替换枚举或选取新源。

**无需安全半径。** `originalSelected_radius_le_one` 证明每个原 reciprocal-grid 源球半径 `r_n=1/(k_n+1)≤1`，而 `originalSelected_sheetInverse_height_lt_one` 用原 allocated cell 包含于原源球证明实际 inverse 高度 `|h|<1`。原 canonical COV 行列式证书已有整 cell 的 `D>0` 和 `J_n=G_0/D`，故本文件证明 `J_n≥1/4`。高斯投影损失至多 `e^{1/2}`。因此对于**任意**原 sheet-centred selected cell、其**整个**实际 chart image、任意 `q`，Lean 证明

\[
G_q(\pi z_n(w))\le K'_q J_n(w)\,\mathrm{gaussianWeight}(z_n(w)),\quad
K'_q=4(1+108^q+54^q+162^q)e^{1/2}.
\]

这不是较窄的 `r_n≤1/8` safe-window 比较；代价是显式常数较大。`originalSelected_allSheet_projectedGq_lintegral_le_sourceLikelihood` 经真实 selected inverse COV，将左侧乘**同一实际 residual likelihood** 后的 image lintegral 控制于同一原 allocated source cell 的真实 likelihood。`periodicOriginalSelectedProjectedGqCharge_allSheet_le_cellLikelihood` 接入项目的标准二维 Gaussian 先验。

**全部 sheet 标签可数总预算。** `originalSelectedSheetIndices` 直接定义为原 canonical allocation 中字面 label 为 `Sum.inl ()` 的 index 集。`periodicOriginalSelectedProjectedGqCharge_allSheetLabels_le_evidence` 对每个正噪声精确证明

\[
\sum_{n:\,\mathrm{label}(n)=\mathrm{sheet}}Q_{q,\varepsilon,n}
\le \mathrm{ofReal}(K'_q)\;\mathrm{ofReal}\bigl(c_2\,\mathrm{periodicEvidence}(\varepsilon)\bigr),
\]

其中 `Q` 是 [`periodicOriginalSelectedProjectedGqCharge`](../N2PeriodicOriginalSelectedGqSourceMassReverse20260927.lean) 定义的真实 image 侧 Gaussian-normalized `G_q(π inverse_n(w)) × residualLikelihood(inverse_n(w))` 的 ENNReal lintegral；`c₂=standardGaussianNormalizingConstant 2`。证明对**同一原 allocated source cells** 用可数不交积分等式，再用已证标准 Gaussian evidence 精确校准。它不需要 chart-image 的统一有限重数，不需要 common image majorant，也不需要任何 `n→k_n` 的增长断言。已经证明的 `periodicEvidence(ε)=O(ε)` 可在单独的渐近消费者中调用；本定理没有凭点态比较插入额外 \(\varepsilon\) 因子。

**边界。** 本定理覆盖全部原 sheet-labelled indices 的上述**带 likelihood 的投影 Gq 图像收费**；它不覆盖 isolated-labelled cells（其真实 likelihood `O(ε²)` 已另证），也不自动给出完整 selected allocation 上无 likelihood 的内禀 `G_q` 线积分或 generic NSR-S 的 owner-fibre `G_q` 定理。离 sheet／cemetery、全分配后验识别、N1 原选定 strict-IFT 源的无限平移统一性仍需各自证据。严格区分这些命题，不能把当前总预算改写成未证明的更强接口。
