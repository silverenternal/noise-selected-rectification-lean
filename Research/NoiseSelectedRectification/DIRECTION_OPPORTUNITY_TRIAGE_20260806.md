# 数学侧成果与独立方向机会盘点（2026-08-06）

## 结论

当前最值得继续投入、也最可能形成独立数学主张的方向只有一条：

> **Noise-selected posterior laws on nonproper countably stratified singular fibres.**

具体说：对小高斯残差噪声下的 nonlinear inverse problem，研究真实归一化 posterior
law 在非紧、可数、clean、可变余维 fibre 上的极限；最低 normal codimension 的
strata 被噪声选择；极限权重由 frame-invariant normal Gram / Fixman 型几何量给出；
同时给出 escaping posterior sharpness，说明全局 tightness / tail 条件不可省。

这不是“重新证明 flow matching/rectified flow”，也不是 regular coarea/Fixman
公式本身。独立性只来自组合缺口：

- nonproper；
- countable stratification；
- variable codimension competition；
- actual finite-noise posterior law，而非 proxy integral；
- intrinsic geometric tail criterion；
- realised non-tightness sharpness。

本轮复盘不重搜已经排除的 dynamic/RLF/Brenier/generator/普通 flow-matching
路线；只对仍可能支撑独立主张的 P1 相关邻域做定向核验。结论没有改变：
P1 是唯一主线，P2 只保留为低优先级备选证据线。

## 已有成果分级

### A. 可作为主论文骨架的成果

- `P1CertifiedPhysicalAtlasTheorem.lean`：已经把问题收窄到 certified physical
  atlas 类，并给出 actual posterior probability laws 与 bounded-Lipschitz
  convergence 的装配框架。
- `P1ActualPosteriorAssembly.lean`：已经完成 posterior numerator / denominator /
  quotient 的实际装配接口，特别是 N-then-epsilon head-tail 控制。新增的
  `exists_head_actualCountableHeadTail_tsum_error_bound_eventually_of_limit_majorant`
  使得 O2 证明可以先用 summable majorant 选择有限 head，再进入小噪声局部估计。
  进一步的 Banach-valued head/tail/majorant endpoints 已通过 focused Lean 构建，
  因此向量值 observables 现在也服从同一套 actual posterior assembly 纪律：
  先装配真实 chart series 与真实 complement，再由独立 scalar evidence 归一化。
- `P1CountablePlanarTubeMass.lean`、`P1IntrinsicEnergyAtlasCertificate.lean`、
  `P1DerivativeLinkedEnergyAtlasCertificate.lean`：已经把一部分 tail / tube /
  normal Gram 预算从几何量推出，而不是完全假设一个 `Summable` envelope。

这些成果说明主线不是空概念；但一般 nonlinear `F` 到 physical atlas 的自动生成仍未完成。

### B. 可作为 sharpness 的成果

- `P1EscapingPosteriorMeasureTightness.lean`：已有真实 `withDensity` posterior
  family 的 non-tightness 例子。这能支撑“局部 clean branch asymptotics 不足以推出
  全局 posterior law”的必要性论证。

这个方向单独偏窄，不应独立包装成主论文；它应作为主定理假设必要性的 sharpness section。

### C. 可作为非空性与验收族的成果

- `P1PeriodicMixedCodimensionPublicationTheorem.lean`：给出非紧、周期、mixed
  codimension 的 explicit posterior-law witness。
- radial / periodic / single-integral atlas 系列：可以用来检查一般 P1 的每个假设是否
  真能实例化。

这些是强正例和 reviewer test family，但单个 explicit model 不足以承担主论文独立性。

## 外部文献压力

### 本轮定向调研记录

本轮只核验仍会压缩 P1 表述空间的近邻文献。核心发现如下：

- Xu--Wu--Zeng--Paisley--Zhao 的 CoCoS / co-area correction 工作明确处理
  physics-constrained generation 中的 hard-constraint posterior，并指出小残差噪声极限会携带
  co-area/Fixman Jacobian。因此“加 Fixman 因子”本身不能作为原创。
  项目剩余空间只在 regular full-rank manifold 之外。
  参考：<https://arxiv.org/abs/2606.04804>。
- Cottom--Olsson 的 constraint residual / graph posterior 工作直接覆盖
  equality-constrained inverse problems 中 residual posterior 与 determinant-corrected
  target 的差异。它的近邻性很强，但其假设是 unique solution graph 与 nonsingular
  state Jacobian；这仍未覆盖 nonproper、countable、variable-codimension fibre。
  参考：<https://arxiv.org/abs/2606.09594>。
- Au--Graham--Thiery 的 manifold lifting 处理 vanishing-noise posterior 在
  low-dimensional submanifold 附近集中的 MCMC 问题。它说明 regular manifold
  posterior/sampling 已经成熟；P1 不能退化成“posterior lives near a manifold”。
  参考：<https://discovery.ucl.ac.uk/id/eprint/10169057/>。
- Minea--Păltănea 的 countably infinite maxima Laplace 方法说明“可数 Laplace tail”
  不是新发现。P1 必须把可数性推进到 actual posterior law、clean strata、mixed
  codimension 与 escaping sharpness，而不是只做 scalar exponential integral。
  参考：<https://rms.unibuc.ro/bulletin/volumes/58-1/node8.html>。
- Watanabe singular learning theory/RLCT 体系覆盖奇异模型中的 Bayesian
  asymptotics，且用 resolution theorem 与 birational invariants 描述奇异学习行为。
  这要求我们明确区分：P1 是 fixed observation + small residual noise + actual posterior
  law，不是 large-sample marginal likelihood/RLCT。
  参考：<https://sites.google.com/view/sumiowatanabe/home/singular-learning-theory>。
- Geometric/clean-manifold Laplace 方法已有大量成熟工作。例如 smooth manifold
  minimum-set 的 multidimensional Laplace asymptotics 已有文献；这继续压缩
  “局部 tube/Laplace 展开”的原创空间。
  参考：<https://link.springer.com/article/10.1134/S0001434615050235>。

因此，P1 的可主张性不来自任何单项关键词，而来自一个组合缺口：
**actual posterior probability law + nonproper countable clean stratification +
variable normal codimension competition + derived intrinsic tail/tightness +
realised escaping sharpness**。

### 1. Regular coarea / Fixman 已有人覆盖

CoCoS 近期工作明确指出 hard constraint posterior 需要 co-area/Fixman correction，
否则 posterior measure 会偏；这覆盖了“constraint sensitivity correction”本身。
Cottom--Olsson 进一步说明 residual penalty、graph posterior、determinant-corrected
targets 在 equality-constrained Bayesian inverse problems 中并不自动等价。

结论：我们不能把“coarea correction / determinant correction”作为原创点。P1 必须强调
regular full-rank 情形之外的非紧可数分层和变余维 posterior-law 重组。

### 2. Countable Laplace 已有前例

Minea--Paltanea 已研究 countably infinite global maximum points 的 Laplace 方法。
这说明“可数极大点”不是新概念。

结论：我们的主张必须超出 countable scalar Laplace integral，进入 posterior law、
clean strata、mixed codimension、noncompact tail criterion 和 escaping sharpness。

### 3. Geometric Laplace 覆盖 regular critical geometry

geometric Laplace 方法已经处理 manifold/critical geometry 下的一阶渐近。

结论：单 chart、regular manifold、固定 compact tube 的局部公式不能作为新贡献。

### 4. Singular learning theory 是相关背景但不直接覆盖

Watanabe/RLCT 体系处理奇异统计模型的大样本边际似然和学习系数，理论宽度很大。

结论：投稿前必须做 theorem-level 排除；但当前 P1 的 fixed observation、small residual
noise、actual posterior law、nonproper countable fibre 问题与 RLCT 主对象不同。

### 5. Rectified-flow / flow-matching 理论不应作为纯数学主线

rectified flow、c-rectified flow、Gaussian interpolation flow 等工作已经覆盖很多
endpoint-preserving transport、regularity、OT convergence 和统计保证问题。

结论：P2 “coupling-sensitive Gaussian interpolation”目前只能作为备选低优先级方向。
除非能证明一个真正新颖的 dependent Gaussian self-coupling blow-up / threshold
定理，否则不应重启为主线。

## 方向排序

| 排名 | 方向 | 机会 | 风险 | 决策 |
|---|---|---|---|---|
| 1 | P1 非紧可数分层 Gaussian residual posterior law | 最大；有 Lean 骨架、正例、反例、外部文献缺口 | O2 的 nonlinear `F` 到 atlas/tail/coarea 推导仍硬 | 主线推进 |
| 2 | P1 escaping posterior sharpness | 清晰、有真实 posterior measure | 单独太窄 | 作为主论文 sharpness |
| 3 | P1 periodic/mixed witness | 能证明 theorem class 非空 | 单例不够宽 | 作为正例/附录 |
| 4 | P2 coupling-sensitive interpolation | 若能做 sharp threshold 可能有独立性 | 近两年 RF 理论很密，容易被覆盖 | 低优先级备选 |

## 每个可能方向的当前裁决

### P1/R1：非紧可数变余维 posterior law

这是唯一值得继续投入的独立主张方向。它已经有三类硬资产：conditional theorem
assembly、真实 non-tightness sharpness、explicit mixed-codimension positive witness。
投稿前必须补齐 O2：从 nonlinear clean-fibre geometry 自动推出 atlas/tube/coarea、
tail/DCT、near-level complement、positive live denominator 和 variable-codimension
law reassembly。

### P1/R2：escaping posterior sharpness

已经足够强，但单独发表面太窄。最合理用法是作为 P1 的必要性定理：如果没有全局
tightness/complexity 条件，真实 finite-noise posterior family 可以逃逸，局部 branchwise
Laplace 极限不足以控制整体 posterior law。

### P1/R3：periodic/mixed-codimension witness

它证明 P1 theorem class 非空，也能作为所有一般假设的验收族。它不应被包装成主贡献；
单个显式模型会被审稿人视为 example paper，除非与 R1 的一般定理闭合。

### P2：coupling-sensitive Gaussian interpolation

暂不主攻。若未来重新打开，必须证明 dependent Gaussian self-coupling 的 sharp
blow-up/threshold/classification 定理；仅有 caustic 计算、ODE regularity 或工程 freeze
解释不够。

## 最可能成功的独立主张

建议把第一篇数学论文的中心命题收敛为：

> 给定一个可由 nonlinear `F` 验证的 nonproper countably clean-fibre geometry
> certificate，small-noise Gaussian residual posterior laws 在 bounded-Lipschitz
> 拓扑下收敛到最低余维 strata 上的 normal-Gram 加权 Hausdorff mixture；并且如果
> intrinsic tail / near-level complement 条件失败，则存在实际 posterior mass escaping
> 的 sharpness 反例。

这个命题足够独立，因为它不是单纯 regular coarea，也不是单纯 Laplace countable maxima，
也不是 singular learning/RLCT 的大样本模型选择问题。

## 下一步必须补齐的门槛

1. **O2 clean fibre 到 atlas/tube/coarea 的真实推导。**  
   不能继续把 physical allocation、trace partition、tail majorant 当作外部假设。

2. **统一几何积分条件。**  
   需要从 normal radius、singular scale、prior-weighted volume growth、overlap
   multiplicity、near-level complement decay 推出 N-then-epsilon control。

3. **variable-codimension posterior law 重组。**  
   需要把不同 normal codimension 的 epsilon 阶数竞争和 bounded-Lipschitz law
   convergence 放入同一个定理。

4. **敌对式文献核验。**  
   重点核 Barbe/asymptotic-set、Morse-Bott/clean critical manifold Laplace、
   singular learning/RLCT、coarea posterior、residual penalty inverse problem。

5. **投稿口径控制。**  
   论文标题应接近 “Noise-selected posterior laws on nonproper countably stratified
   fibres”，不要使用过宽的 “Flow Theory” 作为首篇主张。

## 对 de novo 侧的具体意义

这套理论的实际价值不是直接保证 GNINA/QED/PoseBusters 提升，而是给出一个明确的
算法约束：

- 多分支候选不能在 materialization 前做坐标/edge-logit 均值；
- 每个 branch 必须保留 identity、normal Gram、rank、unresolved mass 和 validation state；
- 推理控制器只能对 verified 或 diagnostic-only 的 branch law 采取不同策略；
- 如果 mass escaping 或 unresolved branch mass 不可控，应该 abstain 或扩展枚举，而不是强行输出单个平均分子。

这正好对应 de novo 侧现在的核心痛点：decoder/materialization 和推理外工程不能把
多峰、多图、多构象的后验结构压成一个均值对象。

## 当前判断

P1 是唯一值得继续打磨成独立主张的方向。  
P2 可以保留为备用理论线，但不应分散主线证明资源。  
接下来所有 Lean 工作都应服务于一个目标：把 P1 从 conditional assembly theorem
推进为由 nonlinear `F` 的几何条件自动生成的 actual posterior-law theorem。

本轮 focused 构建核验：`lake build Research.NoiseSelectedRectification.P1ActualPosteriorAssembly`
已通过；新增 Banach head/tail/majorant theorem 只依赖 Lean/mathlib 标准公理边界
`propext`, `Classical.choice`, `Quot.sound`，没有新增局部 `axiom` 或 `sorry` 作为结论支撑。
