# 数学成果与独立主张方向盘点（2026-08-06）

## 结论先行

目前**最有希望形成独立数学主张的唯一主线**是 P1：

> 对非紧、可数、clean 且可变余维的 fibre，给出小高斯残差噪声后验的
> 完整 bounded-Lipschitz 极限；最低法余维 strata 选择极限质量；并从一个
> 可检查的内禀几何积分条件推出全局 tail / domination，而不是把
> `Summable` majorant 当假设；同时给出真实平滑后验逃逸的 sharpness 反例。

它还**不是已完成定理**，也不是新颖性结论。现有成果足以说明这个方向有真实
非平凡内容和可验证的试金石；能否独立发表，取决于下文的 P1 三个硬门槛。

其余路线中，固定正 refresh 的 dynamic-plan、局部导数、coarea/Fixman 系数、
单一 regular graph 的残差后验极限均已有成熟理论或直接先例；它们是可靠基础，
但不能包装成项目独创定理。

## 二次调研后的优先级判断（2026-08-06）

本轮只复查尚未排除的方向。R4/R5 中的 dynamic-plan、RLF、Brenier、generator、
nonlinear PDE 叙事已经在前一轮被降级为背景基础，本轮不再消耗检索预算。

| 方向 | 当前结论 | 独立主张机会 | 下一步 |
|---|---|---|---|
| P1/R1：非紧、可数分层、变余维 residual posterior law | **唯一主线** | 中等且真实：只要能从 `F` 的几何量推出 physical atlas、tail、trace、denominator，而不是假设它们 | 继续收窄 theorem class，优先证明 certified atlas 可由一类 clean fibre 自动生成 |
| P1/R2：escaping posterior non-tightness | **支撑 sharpness** | 单独偏窄；作为 P1 必要性/失败模式很强 | 保持为 sharpness section，不再单独扩成主论文 |
| P1/R3：周期 mixed-codimension 与其它 explicit law | **正例/附录** | 单例不足以成为强主张；可作为非空性和 reviewer test family | 用它检验一般 P1 的每个假设是否真的可由几何推出 |
| Regular coarea/Fixman residual posterior | **已被外部覆盖** | 不能主张 | 只作为 baseline theorem 引用 |
| Singular learning / RLCT / resolution | **背景相近但对象不同** | 可用于 prior-art positioning，不直接覆盖 P1 | 仅在投稿前做 statement-level 排除 |

更新后的最强可主张形式应避免“Flow Theory”或“后验速度场理论”这种过宽标题。
更合适的标题级主张是：

> **Noise-selected posterior laws on nonproper countably stratified fibres.**

更具体地说：对小高斯残差噪声下的 nonlinear inversion，证明一个
nonproper/countable/variable-codimension fibre 的实际归一化 posterior law
收敛定理；最低余维 strata 被选择；混合权重由 normal Gram/Fixman 型系数给出；
并给出真实后验非 tight 的 sharpness 例子说明全局几何条件不可省。

这条路线的机会来自“组合缺口”：regular constraint/coarea 文献通常要求 full
row rank 或固定正则 manifold；singular learning 文献处理大样本统计和 RLCT；
classical Laplace 文献处理 critical set 渐近，但通常不把 **actual finite-noise
posterior law + nonproper countable stratification + variable codimension
competition + tightness sharpness** 同时放进一个可检查定理。

## 已有成果的证据分级

| 级别 | 已有内容 | 可说什么 | 不能说什么 |
|---|---|---|---|
| Lean 已核验 | 可数选择/归一化代数、局部 normal Gram、局部 tube/COV 接口、周期 mixed-codimension witness 的具体后验收敛、非紧单 fibre 的变 Jacobian 后验收敛 | 已有一组严格的正例、局部几何和 law-level 装配组件 | 已有一般 countable variable-rank coarea 定理 |
| 真实 sharpness 链 | `P1EscapingPosteriorMeasureTightness.lean` 已把平滑、可数 clean 零纤维上的实值紧集质量结论提升为实际 `withDensity` 概率后验族非 tight | 纯局部 branch 渐近不足以推出全局后验 tightness | 已证明任意一般 G_q 条件的必要性 |
| 外部定理接口 | 固定正 refresh 的选定条件速度、有限 action、弱连续方程；以 AGS 得到 dynamic plan | 有一个明确的 preterminal superposition 结论 | 零 refresh 极限、RLF、确定性 endpoint/Brenier selection |
| 条件性蓝图 | `P1StratifiedActualPosteriorLaw`、`P1NoncompactAtlasDerivedTail` 等给出已命名的装配接口 | 清楚知道一般定理还缺哪些量 | 把假设输入的局部 COV、allocation trace 或 tail 当作已经由 `F` 推出 |

所有 Lean 文件仍必须按 `NSRTrustedBoundary.lean` 做无 `sorry` / 无项目局部公理核验；
这只认证形式声明，不认证外部分析桥、文献新颖性或投稿等级。

## 路线比较与文献核验

### R1（优先）：非紧分层 Gaussian residual posterior selection

**拟主张。** 令 `F : R^d → R^m` 的 fibre 是可数个 clean embedded strata；
各 strata 可有不同 normal codimension。对
`pi(x) exp(-|F(x)-y|²/(2 epsilon²)) dx` 的归一化后验，证明最小余维 strata
占据极限质量，且后验在 bounded-Lipschitz 拓扑收敛到带正确
`pi / sqrt(det(A* A))` 权重的 Hausdorff mixture。真正新增点只能是：

1. 一个由 tube radius、normal lower scale、remainder、Jacobian/prior distortion、
   overlap 和高斯权重组成的**单一内禀积分条件**推出所有可数 chart 的 DCT/tail；
2. physical allocation / normal trace / cross-stratum incidence 不改变主系数；
3. 平滑后验逃逸例子说明没有全局机制时，局部 clean 渐近不能保证 tightness。

**已核对的最近文献。**

- CoCoS / co-area correction sampling（2026）把 hard-constraint residual
  posterior 与 stochastic interpolants 结合，核心仍是 regular constraint 上的
  co-area correction / Fixman 型权重。它说明我们不能把“coarea correction 能进
  生成过程”当原创；但其 regular-constraint 设置没有给出非紧可数分层、变余维竞争
  和 escaping sharpness 的 posterior-law theorem。
  [arXiv:2606.04804](https://arxiv.org/abs/2606.04804)
- Xu et al. 的 Theorem 1 已涵盖**全行秩** regular fibre 的 residual-noise
  coarea 极限及 Fixman 因子；其 Assumption 1 要求 fibre 上处处 full row rank，
  因而不涵盖变余维/分层竞争。P1 不得重述该 regular 结论。
  [原文 Theorem 1](https://arxiv.org/html/2606.04804#S5.SS1)
- Cottom--Olsson 对唯一 regular graph 的 Gaussian penalty limit 已显式假设
  tube 外质量衰减、缩放后的 DCT majorant 和有限正归一化常数。P1 的可发表
  分离点是**从几何条件推出**这类控制并处理可数、变余维 strata，而非又假设一个
  `H_res`。
  [Assumption 2 与 Theorem 1](https://arxiv.org/html/2606.09594v1)
- Léger--Vialard 的 geometric Laplace theorem 覆盖单一 regular graph、统一 tube
  和外部 energy gap；它排除了把一张 chart 的局部扩展当创新。
  [论文页面](https://doi.org/10.2140/paa.2023.5.1041)
- Minea--Paltanea 已证明可数极大点的 Laplace 展开需要处理一个剩余端点质量；
  它是逃逸反例的直接思想前例，而不是 P1 的替代。
  [论文](https://rms.unibuc.ro/bulletin/pdf/58-1/articol_7.pdf)
- Watanabe 的 singular learning theory 是更宽的奇异后验背景，但研究大样本
  统计学习、resolution/RLCT 与重整化后验；它不自动给出本项目固定观测、
  小残差噪声、非紧可数 clean fibre 的原始 posterior law。
  [综述](https://arxiv.org/abs/2211.10049)

**新颖性判断。** 如果最终 theorem 仍要求“给定可数 chart envelope、
给定 denominator、给定 physical allocation、给定 trace partition”，它只能算
conditional assembly theorem；投稿价值有限。真正有机会的独立贡献必须至少消掉两类
外接假设：

1. 从一个内禀 `G_q` 或等价几何场推出 countable tail / DCT majorant；
2. 从 nonlinear clean-fibre geometry 推出 physical allocation 和 trace，不允许
   allocation 改变 leading coefficient；
3. denominator 至少在 static atlas 情形由 constant-one observable 的同一套
   reassembly 推出，而不是单独假设。

其中第 3 点已经有 Lean 进展：
`certifiedStaticAtlas_denominator_tendsto_of_constant_reassembly`。这不是一般 P1
完成，但它实质性降低了 theorem class 的外接假设数量。

**P1 硬门槛。**

1. 写出并证明一个比 Cottom--Olsson Assumption 2 更强的结论：`G_q` 必须由
   `F` 的可检查几何量构成，并推导（而不是命名）尾部、局部 DCT 和归一化。
2. 在至少一个真正非紧、可数、**变余维**的 explicit map 上逐项验证，含 physical
   tube allocation、cross-stratum incidence 和完整 ambient posterior law；周期
   witness 是候选，但须避免用其专门解析估计偷代一般步骤。
3. 完成逐定理敌对式文献表。若最终命题退化为 regular fibre 或预设
   `Summable` envelope，则立刻降级为已有理论的技术重写，不投稿为新定理。

**判断。** 这是唯一同时具备“仍可严格区分已有文献”“可用现有 Lean 资产推进”
“对计算分支选择有直接解释”的路线。成功概率仍是中等而非保证；它比数学四大
目标现实得多，完成后更适合 analysis / probability / inverse-problems 的专家审稿。

### R2（P1 的 sharpness 部分，而非独立主线）：escaping posterior non-tightness

已有显式平滑 `F : R → R`、可数 clean 零纤维和真实 Gaussian likelihood 的模型，
其中每个固定紧集的归一化后验质量沿噪声序列趋零。这说明“每一 branch 都局部
正常”不排除质量逃逸。`P1EscapingPosteriorMeasureTightness.lean` 现已定义实际
`withDensity` 概率后验，证明其显式正噪声子序列在 Mathlib 的
`IsTightMeasureSet` 意义下非 tight，并已通过 trusted-boundary 检查。

该反例单独通常只够作 P1 的 sharpness section：Minea--Paltanea 已表明 countable
Laplace 问题会出现剩余质量，故“发现一个逃逸例子”本身不够宽。它的价值在于对 P1
的全局几何条件给出不可回避的失败模式。

### R3（正例与可发表附录）：显式 noncompact / mixed-codimension laws

项目已形式化三类很有用的模型级结论：

- `F(x,y)=exp(-x)y` 的单一非紧 clean fibre，含 nonconstant normal Jacobian 和
  unrescaled ambient posterior law；
- 周期 mixed-codimension map 的 sheet 对 countable isolated branches 的实际
  codimension selection、collapsed-rescaled law 及 ambient law；
- radial countable-circle family 的可数 mixture / coefficient 和局部 normal profile。

它们证明 P1 不是空泛的符号框架，适合作为 theorem 的 test family 和数值/形式化
附录。不过“一个例子的完整收敛”不太可能独立构成强纯数学论文；其最佳用途是检验
R1 的假设能否真由 `F` 导出，并为 sharpness 给出正、反两个极端。

### R4（已排除为主张）：fixed-positive-refresh conditional velocity + dynamic plan

当前结果是：显式 selected field、slice-wise Bayes/Fubini 校准、联合可测代表、
有限二次 action 与 preterminal weak continuity equation；再经 Ambrosio--Gigli--Savaré
superposition 得 dynamic plan。这个方向数学上正确且对模型叙事有用，但本质上是把
本项目对象放入已有 superposition 框架，不能单独宣称新定理。

若要重新激活，必须先证明**全分支** `c → 0` 的统一 vector/scalar majorant、终端
two-parameter remainder 和 path-law identification；这远超过当前证据。RLF 亦依赖
全局 Gaussian Sobolev/divergence 和 negative-divergence 指数可积性。相关 RLF 基础
由 [Ambrosio--Figalli](https://arxiv.org/abs/0803.1359) 给出；当前不重搜、不立项。

### R5（已排除为主张）：Brenier / generator / nonlinear PDE / “Flow Theory”

目前没有小 refresh field 极限、没有半群、没有全局 RLF，也没有 Brenier selection。
这些命题若从现有引理直接跳到结论会是伪定理风险，故保留为长期应用动机，不能再占用
P1 的证明预算。

## 对 de novo 的严格可迁移含义

R1 不会自动提升 GNINA、QED 或 PoseBusters；Lean 证明不能代替训练。不过它给出一条
明确的算法设计约束：在多支语义图 / 几何候选之间，不能在 materialization 前取
logit 或坐标均值。应保留完整 branch identity，以稳定对数权重处理已枚举分支，并对
normal Gram、最小正奇异值、未枚举质量和验证状态分别记录。

只有在理论条件可验证时，分支层才可输出“verified”；通常神经网络 Jacobian 只应是
`diagnostic_only`。当 branch identity 或未枚举质量不明时，推理控制器应 abstain，
而不是把后验均值交给 decoder。该层必须接入现有 semantic materialization、
noise bias、adaptive reflow、channel freeze 的接口，不能复制 Flow Matching 主线或
宣称为药学指标的理论保证。

## 未来两周的决策顺序

1. R2 的真实概率测度非 tight 定理已经完成；将它固定为 P1 的 sharpness 基线，
   不把它误报为一般 G_q 的必要性。
2. 对 R1 写出一个**窄而完整**的 theorem：先限定为具有明示 physical allocation 和
   可验证单一 `G_q` 的非紧变余维类；证明该条件如何导出 Cottom--Olsson 类型的
   outside-tube / DCT，而不是直接挑战最一般 clean stratification。
   这一项现在已有 Lean 入口：
   `P1CertifiedPhysicalAtlasTheorem.lean`。它证明 certified physical atlas
   类上的真实 pushed posterior probability law、bounded-Lipschitz 收敛、由单一
   `G_q` 推出的 chart-tail summability/vanishing。它仍把 atlas/trace/incidence
   作为几何输入，因此不是任意 clean fibre 定理。
3. 周期 mixed witness 已收束为
   `P1PeriodicMixedCodimensionPublicationTheorem.lean`：
   它给出实际非紧变余维 posterior law、sheet selection、ambient BL 极限和真实
   非 tight sharpness 的可引用入口。下一步不是重复证明该 witness，而是判断能否把
   这些物理 allocation、trace/incidence 和 `G_q` 条件提升到一个窄类 theorem。
4. 若某个 allocation/incidence 条件只能作为外加 `Prop` 存在，则继续缩窄类别或诚实停止。
5. 最后再判断能否向一般 clean fibre 推广。若第 2--4 步失败，保留结果为高质量
   formalized examples + sharpness，而不再宣传一般 P1。

这份选择只保留 R1 的研究预算；R2/R3 服务于它，R4/R5 被明确排除，除非未来出现一条
能严格超过已有定理、且不依赖未证前提的新命题。

## 检索记录与局限

本次核对的是原始论文/预印本的 theorem-level 页面或官方出版页，而非关键词缺失：
Xu et al. 的 full-row-rank Assumption 1 与 Theorem 1，Cottom--Olsson 的 unique-graph
Assumptions 1--2 与 Theorem 1，及现有 P1 comparator matrix。尚未对全部非紧
Morse--Bott/stratified Laplace 文献做系统综述，故“没有找到覆盖 P1 的文献”不是结论。
最终投稿前仍需由领域专家进行最终 statement-level prior-art review。

*本记录由 AI 辅助整理；所有新颖性与投稿判断均需作者和领域专家最终复核。*
