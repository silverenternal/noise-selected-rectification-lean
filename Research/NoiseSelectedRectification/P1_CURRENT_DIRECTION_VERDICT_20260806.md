# P1 当前数学成果盘点与方向裁决（2026-08-06）

## 裁决

当前最可能形成独立可主张成果的方向仍然是：

> **Noise-selected posterior laws on nonproper countably stratified fibres.**

也就是：对小高斯残差噪声下的 nonlinear inverse problem，证明真实 finite-noise posterior law 在非紧、可数、clean、可变 normal codimension 的 fibre 上收敛；最低 normal codimension strata 被噪声选择；极限权重由 frame-invariant normal Gram / Fixman 型几何因子给出；并用真实 escaping posterior 反例证明全局 tightness / complexity 条件不可省。

这条线不是 flow matching 定理、不是 regular coarea/Fixman 公式本身，也不是 singular learning 的一般重述。它的独立性只可能来自以下组合缺口：

- actual posterior probability law，而不是 proxy integral；
- nonproper countable clean stratification；
- variable normal codimension competition；
- 从几何量推出 tail / DCT / denominator，而不是假设 `Summable` envelope；
- realised non-tightness sharpness。

## 本地已有成果

### 可作为主论文骨架的成果

- `P1CertifiedPhysicalAtlasTheorem.lean`：已证明 certified physical atlas 条件下的 actual pushed posterior probability laws、bounded-Lipschitz 收敛、single-integral atlas tail 和 static denominator calibration。
- `P1ActualPosteriorAssembly.lean`：已把 numerator / denominator / quotient 收敛分解为 finite-head local error、countable tail、literal complement、constant-one denominator 和 normalized observable 的可复用装配接口；并新增 Banach-valued actual numerator / posterior observable assembly，保证向量值观测也必须先由真实 chart series 加真实 complement 装配，再由独立 scalar evidence 归一化。
- `P1GqIntrinsicCellTail.lean` 与 `P1SingleIntegralEnergyAtlasBridge.lean`：已把部分 countable tail 从一个非负几何积分推出，避免纯粹把 `Summable` 当输入。

当前限制：这些仍是 conditional theorem class。Banach-valued assembly 强化的是 law-level observable 端口，不构造 nonlinear fibre geometry。一般 nonlinear `F` 到 certified physical atlas、normal trace、cross-stratum incidence、near-level complement 和 positive-live denominator 的自动推导还没有完成。

### 可作为 sharpness 的成果

- `P1EscapingPosteriorMeasureTightness.lean`：已有真实 `withDensity` posterior probability family 的 non-tightness 反例。它证明局部 clean branch asymptotics 不足以推出全局 posterior convergence。

定位：强 sharpness section；单独作为主论文略窄。

### 可作为正例/验收族的成果

- `P1PeriodicMixedCodimensionPublicationTheorem.lean`：已有非紧 sheet 加可数 isolated branches 的 mixed-codimension witness，包含真实 posterior law、最低余维选择、BL 极限和 probability-measure status。

定位：证明 theorem class 非空，并用于逐项验收一般 P1 假设是否自然产生；不应把单例包装成宽主张。

## 外部文献压力与剩余机会

### Regular coarea / Fixman correction 已覆盖

Xu et al. 的 CoCoS 工作证明 regular hard-constraint posterior 需要 co-area/Fixman Jacobian，且生成/投影/引导若忽略该因子会采错 posterior measure：<https://arxiv.org/abs/2606.04804>。

影响：我们不能把“coarea correction 进入生成/采样过程”当原创。P1 必须严格超出 regular full-rank fibre。

剩余机会：CoCoS 不覆盖 nonproper countable stratification、variable codimension competition、actual posterior-law reassembly 和 escaping sharpness。

### Residual posterior / graph posterior 是最危险近邻

Cottom--Olsson 研究 equality-constrained inverse problems 中 full-space Gaussian residual posterior、graph posterior 和 determinant-corrected target 的差异：<https://arxiv.org/abs/2606.09594>。

影响：如果 P1 退化为 unique graph、nonsingular state Jacobian 或 determinant correction，就会被覆盖。

剩余机会：P1 必须处理非唯一、可数、非紧、变余维 fibre，并且从几何推出 outside-tube / DCT / denominator 控制。

### Regular manifold posterior sampling 已成熟

Au--Graham--Thiery 的 manifold lifting 处理 vanishing-noise posterior 在 low-dimensional manifold 附近集中时的采样问题，并发表于 JRSS B：<https://discovery.ucl.ac.uk/id/eprint/10169057>。

影响：regular smooth manifold 上的后验几何与采样不是新意。

剩余机会：P1 的对象是 singular value 上的多个 nonproper clean strata 与变余维选择。

### Countable Laplace maxima 与 asymptotic sets 构成强背景

Minea--Paltanea 已处理 countably infinite global maximum points 的 Laplace 方法：<https://rms.unibuc.ro/bulletin/volumes/58-1/node8.html>。Barbe 的 asymptotic sets monograph 覆盖一般渐近集合积分近似：<https://arxiv.org/abs/math/0312132>。

影响：countable tail、Laplace remainder、远端 asymptotic control 本身不能当新意。

剩余机会：P1 的主张必须是 posterior-law topology、clean strata、normal Gram mixture、variable codimension、actual non-tightness 的统一定理。

### Geometric Laplace 与 singular learning 是定位边界

Léger--Vialard 给出 geometric Laplace 一阶项的坐标不变表述：<https://arxiv.org/abs/2212.04376>。Watanabe/Singular Learning Theory 通过 RLCT / resolution 处理奇异统计模型的大样本 Bayesian asymptotics：<https://arxiv.org/abs/2211.10049>。

影响：局部几何 Laplace、坐标不变首项、一般 singular posterior concentration 都不是可直接主张的新意。

剩余机会：P1 是 fixed-observation small residual-noise actual posterior law，不是 large-sample marginal likelihood / RLCT 主问题。

## 方向排序

| 排名 | 方向 | 当前定位 | 裁决 |
|---|---|---|---|
| 1 | P1/R1 非紧可数变余维 posterior law | 唯一主线 | 继续主攻 |
| 2 | P1/R2 escaping posterior non-tightness | sharpness | 作为必要性章节 |
| 3 | P1/R3 periodic mixed-codimension witness | 正例/验收族 | 作为 theorem-class 非空性和附录 |
| 4 | P2 coupling-sensitive Gaussian interpolation | 低优先级备选 | 暂不重开，除非得到 sharp rate/class theorem |
| 5 | dynamic plan / RLF / Brenier / generator / PDE | 已排除主张 | 仅作背景和长期工具 |

## 最可行的独立主张形式

建议首篇数学论文不要使用 “Flow Theory” 作为主标题。更稳的结构是三件套：

1. **主定理**：在一个窄但非平凡的 nonlinear clean-fibre class 上，从单一内禀几何控制量推出 certified physical atlas、tail/DCT、trace、positive denominator 和 actual posterior-law convergence。
2. **正例**：periodic mixed-codimension witness，展示 theorem class 非空，且真正包含非紧、可数、变余维竞争。
3. **反例/sharpness**：escaping posterior non-tightness，证明没有全局 tightness / complexity 控制时 posterior convergence 失败。

## 当前最大风险

1. 若 O2 停在 conditional certified-atlas theorem，发表性会降级为“条件定理 + 形式化正反例”。
2. 若 `G_q` / tail / DCT 仍等价于外加 `Summable` envelope，会被视为 Tannery/DCT 包装。
3. 若 denominator convergence 不能由 constant-one observable 同源推出，证明结构会显得人为。
4. 若 physical allocation / normal trace / cross-stratum incidence 作为黑箱 `Prop` 输入，主系数可信度不足。
5. 若最终 prior-art table 没有 theorem-number / assumption / conclusion 级比较，容易被 CoCoS、Cottom--Olsson、Barbe、geometric Laplace 或 singular learning 文献打穿。

## 下一步优先级

1. **O2 主攻**：选定一个足够宽但可证明的 nonlinear clean-fibre class，构造 certified physical atlas。
2. **从几何推出 single-integral control**：把 tail、local DCT、near-level complement 和 denominator live set 变成 derived quantities。
3. **用 periodic witness 做逐假设验收**：每个一般假设都必须能在 witness 中自然实例化。
4. **扩充 hostile prior-art matrix**：对 CoCoS、Cottom--Olsson、Manifold lifting、Minea--Paltanea、Barbe、geometric Laplace、SLT 做 theorem-number / assumptions / conclusion 表。
5. **de novo 侧只迁移算法约束**：branch identity、normal Gram conditioning、unresolved mass、feasibility reason；不声称 Lean 证明直接提升 GNINA/QED/PoseBusters。

## 对 de novo 的具体意义

P1 的实际价值不是证明药学指标会自动变好，而是给 decoder / inference controller 一个硬原则：

- 不要在 materialization 前对 incompatible semantic branches 做坐标或 edge-logit 均值；
- 保留 branch identity，并对每个 branch 记录 posterior weight、normal Gram、rank、unresolved mass 和 feasibility reason；
- unresolved tail 或 branch identity 不清楚时应 abstain / re-propose，而不是强行输出平均分子；
- branch-aware posterior normalization 与 certificate-carrying semantic materialization 应优先于继续堆外部复推理策略。

## 最终判断

数学侧已经有真实成果：Lean-certified 正例、真实 posterior non-tightness sharpness、certified-atlas 条件主定理骨架和明确 prior-art kill criteria。  
但还没有完成可投稿的宽主定理。  
最可能成功的独立方向是 P1/R1；R2/R3 服务于它；其它已排除方向不要重开，除非出现严格新 theorem statement。
