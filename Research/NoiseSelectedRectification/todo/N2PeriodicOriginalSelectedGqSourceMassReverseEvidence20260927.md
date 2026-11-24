# N2 原 selected sheet 的反向 Gq／源似然收费（2026-09-27）

Lean 源文件：[`N2PeriodicOriginalSelectedGqSourceMassReverse20260927.lean`](../N2PeriodicOriginalSelectedGqSourceMassReverse20260927.lean)。定向验证：在仓库根目录运行 `lake env lean Research/NoiseSelectedRectification/N2PeriodicOriginalSelectedGqSourceMassReverse20260927.lean`，通过；全部八个公开 `#print axioms` 仅有 `propext`、`Classical.choice`、`Quot.sound`。该文件没有 `sorry`、自设公理或隐藏的投稿级结论。

核心常数与逐点结论：记

\[
A_q=1+108^q+54^q+162^q,\qquad
K_q=\frac94 A_q e^{1/128}.
\]

在**原 canonical selected allocation 的一个确实 sheet-centred cell** 上，若它的实际 reciprocal-grid 半径同时满足 `r_n≤1/8` 与 `r_n≤1/(4π)`，则 Lean 已证：其真实 selected inverse `z_n(w)` 的高度 `|h|≤1/8`；水平投影处的 project-defined `G_q` 至多是 `A_q e^{1/128}` 倍的源 Gaussian weight；真实 selected inverse Jacobian `J_n(w)≥4/9`；合并为

\[
G_q(\pi z_n(w))\le K_q J_n(w)\,\mathrm{gaussianWeight}(z_n(w))
\]

对该 cell 的整个实际 chart image 成立。这里没有借用别的图册或把 `G_q` 错认成 image 上共同函数。

`periodicOriginalSelected_COVDensity_integrableOn` 在正噪声下证明真实 COV 密度可积；`originalSelectedSheet_projectedGq_lintegral_le_sourceLikelihood` 随后把上式乘上**相同实际 residual likelihood**，按实际 selected inverse COV 积分。对具体归一 Gaussian 先验，`periodicOriginalSelectedProjectedGqCharge_le_cellLikelihood` 给出

\[
Q_{q,\varepsilon,n}\le K_q\,\mathsf P_0(\text{allocated cell }n\text{ 的 residual likelihood}).
\]

`Q` 包括 Gaussian normalizing constant、`G_q(π z_n(w))`、同一个 residual likelihood，并对实际 selected chart image 用 `ENNReal.ofReal` 的 lintegral 定义。这个不等式本身**没有额外的 \(\varepsilon\) 因子**。

`periodicOriginalSelectedProjectedGqCharge_safeFamily_le_evidence` 对任意 `S⊆ℕ` 证明可数求和版：若 `S` 中每个原 selected index 都有真实 sheet centre 证书，且其实际半径满足上述两个安全条件，则

\[
\sum_{n\in S}Q_{q,\varepsilon,n}
\le K_q\,\mathrm{ofReal}\!\left(c_2\,\mathrm{periodicEvidence}(\varepsilon)\right),
\qquad c_2=\mathrm{standardGaussianNormalizingConstant}(2).
\]

证明只用**同一原 allocation 的源 cell 不交**和 Gaussian 先验／周期 evidence 的精确等式，不用 chart-image 重叠次数。右侧的 `periodicEvidence(ε)=O(ε)` 可由既有周期证据渐近定理另行调用；本文件没有将其偷换成逐点比较直接给出的 \(\varepsilon\) 一致预算。

该文件自身的适用边界：它只覆盖具有 sheet centre 与安全半径证书的 index 子族。后续 `N2PeriodicOriginalSelectedAllSheetGqSourceCharge20260927.lean` 已用较大的显式常数消除安全半径前提，覆盖**全部实际 sheet-labelled indices**；因此不再需要以晚尾 grid-index 增长补此处。isolated-labelled cell、离 sheet 部分和泛型 NSR-S 的完整预算仍须分别接回。两份文件均不证明原 `Classical.choose` strict-IFT source 的无限平移统一性。
