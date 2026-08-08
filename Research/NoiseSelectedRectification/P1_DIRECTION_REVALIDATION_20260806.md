# P1 数学方向再核验与机会排序（2026-08-06）

## 结论

当前最有机会形成独立可主张成果的方向仍然只有一条：

> **Noise-selected posterior laws on nonproper countably stratified fibres**  
> 非紧、可数、变余维 clean fibre 上的小噪声真实 posterior law 极限定理。

这个判断不是因为它听起来最宏大，而是因为它同时满足三个条件：本地已有 Lean-certified 正例和 sharpness；外部文献没有直接覆盖“actual posterior law + 非紧可数分层 + 变余维竞争 + tightness sharpness”的组合；并且它对 de novo 侧的 branch-aware decoder / materialization 有直接约束意义。

已经被排除或降级的方向本轮不再重复检索：generic Flow Theory、Brenier selection、RLF/dynamic plan、QFUS/Frobenius、FlowOE predictive memory、stratified OT branch wall。这些方向目前更适合当工具、背景或工程解释，不能作为当前纯数学主投稿路线。

## 方向排序

| 方向 | 当前定位 | 成功机会 | 需要补的门槛 |
|---|---|---:|---|
| P1/R1：非紧可数分层 posterior law | 主线 | 最高 | 从可检查几何量推出 atlas、tail、trace、denominator，不把 Summable envelope 当假设 |
| P1/R2：escaping posterior non-tightness | sharpness | 中 | 作为主定理必要性章节；单独发表宽度不够 |
| P1/R3：periodic mixed-codimension witness | 正例/验收族 | 中 | 用来逐项验证 R1 假设是否自然产生；不要只靠特例解析技巧 |
| P2：coupling-sensitive Gaussian interpolation | 后续备选 | 低到中 | 需证明依赖 coupling 的 sharp rate/class theorem；目前更像 P1 的算法启发 |

## 外部文献压力点

### Regular coarea / Fixman correction 已覆盖

CoCoS 和相关 co-area posterior 工作说明：在 regular full-rank constraint 上加入 coarea/Fixman correction 不是新贡献。P1 必须避免退化为 regular fibre 的后验密度修正。

关键边界：

- Xu et al. 2026 CoCoS：regular physics-constraint generation with co-area correction。P1 不能主张“把 coarea correction 放进生成过程”是新的。来源：<https://arxiv.org/abs/2606.04804>
- Manifold lifting / co-area posterior：regular constraint manifold 上的 sampling framework。它不处理 countable nonproper variable-codimension fibres。来源：<https://discovery.ucl.ac.uk/id/eprint/10169057>

### Gaussian residual posterior / unique graph 是危险 comparator

Cottom--Olsson 的 Gaussian residual posterior limit 已经非常接近我们的语言，但其设置偏向 regular 或 unique-graph 结构，并显式要求 tube 外质量、scaled DCT majorant、denominator 条件。P1 的机会不是复述这些假设，而是从 noncompact clean-fibre geometry 推出它们，并处理可数分支和变余维竞争。

来源：<https://arxiv.org/html/2606.09594v1>

### Countable Laplace extrema 说明 sharpness 有先例但不覆盖主定理

Minea--Paltanea 已处理可数极大点 Laplace asymptotics 中的剩余项问题。因此“可数极大点会有 tail”不能单独当新意。我们的 surviving claim 必须上升到 posterior-law topology、clean strata、normal Gram mixture 和 actual probability non-tightness。

来源：<https://rms.unibuc.ro/bulletin/pdf/58-1/articol_7.pdf>

### Singular learning / RLCT 是背景，不是直接替代

Watanabe 系列处理 singular statistical learning、RLCT 和 large-sample Bayesian asymptotics。它与 P1 相邻，但对象不同：P1 是 fixed observation、small residual noise、actual finite-noise posterior law；不是 large-sample posterior 或 marginal likelihood asymptotic。

来源：<https://arxiv.org/abs/2211.10049>

### P2/OU generator 的近邻过强

Rectified flow、Gaussian interpolation regularity、transport-cost descent 和 nonlinear semigroup/product formula 已有很强外部基础。P2 若要独立，必须证明 coupling-sensitive 的 sharp blow-up/stability theorem，而不是再证明 rectified flow 或 polar flow。

已知压力源包括：

- Rectified flow / Gaussian interpolation regularity 方向；
- Angenent--Haker--Tannenbaum 的 fixed-marginal transport-cost descent；
- Modin/Jansson--Modin 的 polar-factor geometry；
- Crandall--Liggett/Chernoff 类型 product/semigroup theory。

所以 P2 暂时不作为主线，只保留为 P1 的算法启发：caustic/stiffness proxy 可以指导 re-noise、integration tolerance、channel freeze，但不能宣传为已证数学主张。

## 现有成果盘点

### 已经可以严肃对外说的内容

1. **正例存在**：`P1PeriodicMixedCodimensionPublicationTheorem.lean` 已把 periodic mixed-codimension witness 收敛包成可引用入口，说明非紧、可数、变余维 posterior-law 现象不是空概念。
2. **失败模式真实**：`P1EscapingPosteriorMeasureTightness.lean` 把 escaping sharpness 提升到实际 probability measures 的 non-tightness，而不是形式 proxy。
3. **条件主定理骨架存在**：`P1CertifiedPhysicalAtlasTheorem.lean` 已证明 certified physical atlas 条件下的 actual pushed posterior laws、BL 收敛、tail summability/vanishing 和 static denominator calibration 链。
4. **分母/商结构在变强**：constant-one observable、positive live set、eventual evidence floor、normalized-observable quotient error gate 已经从零散假设变成可复用 theorem package。

### 还不能说的内容

1. 还没有完成一般 nonlinear clean-fibre theorem。
2. 还没有从 `F` 的内禀几何自动推出 physical atlas、trace/incidence 和全部 actual numerator remainder。
3. 还没有 theorem-number 级最终 prior-art matrix；当前只是方向选择级核验。
4. 还不能把任何 de novo 指标提升归因于 Lean 证明。

## 最可能成功的独立主张

推荐把论文级主张压缩成三件套：

1. **主定理**：在一个明确、可审查、非平凡的 noncompact/countable/variable-codimension clean-fibre class 上，从单一内禀几何控制量推出 posterior-law convergence。
2. **正例**：periodic mixed-codimension witness 验证 theorem class 非空，且确实包含最低余维 selection 与可数高余维分支竞争。
3. **sharpness**：escaping posterior non-tightness 证明没有全局 tightness/complexity 条件时，局部 clean 渐近不能控制 actual posterior law。

这比“Flow Theory”更窄，但更可能成功。宽标题容易被 regular coarea、optimal transport、nonlinear semigroup 或 singular learning 文献击穿；P1/R1 的窄标题反而有清楚的 statement-level 缺口。

## 下一步执行优先级

1. 继续 O2：从一个窄但真实的 nonlinear clean-fibre class 构造 certified physical atlas。
2. 把 `G_q` / tail / DCT 变成 derived theorem，而不是 hypothesis。
3. 用 periodic witness 做逐假设验收：每个一般假设都必须在 witness 中自然实例化。
4. 扩展 prior-art matrix 到 theorem-number / assumption / conclusion 级别。
5. 将 de novo 侧落地限定为算法约束：branch identity、normal Gram conditioning、unresolved mass、feasibility reason；不声称数学证明直接提升 GNINA/QED/PoseBusters。

## 对 de novo 侧的明确意义

P1 不能直接证明药学指标提升，但它能给模型/推理架构一个强原则：

- 多分支候选在 materialization 前不能做坐标或 logit 均值；
- decoder 应保留 branch identity 并显式归一化分支权重；
- normal Gram、最小正奇异值、unresolved mass 和 feasibility reason 必须成为 controller 输入；
- 当 branch identity 或 tail mass 不清楚时，controller 应 abstain/re-propose，而不是强行复推理。

因此 P1 最直接的工程落点是：**branch-aware posterior normalization + certificate-carrying semantic materialization**。

