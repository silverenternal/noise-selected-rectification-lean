# 数学侧存活方向与独立主张机会审计（2026-08-06）

## 结论

本轮只复查尚未被排除的方向。结论不变但更收敛：

> 最有可能成功的独立数学主张是  
> **Noise-selected posterior laws on nonproper countably stratified fibres**。

也就是：对小高斯残差噪声下的 nonlinear inversion，研究真实 finite-noise posterior
law 在非紧、可数、clean、可变余维 fibre 上的极限；最低 normal codimension 的
strata 被噪声选择；极限权重由 frame-invariant normal Gram / Fixman 型几何量给出；
并用 escaping posterior 证明全局 tightness/complexity 条件不可省。

这条路线仍未完成宽主定理。当前最有价值的下一步不是继续扩口号，而是证明：

1. certified physical atlas 可由一个具体 nonlinear clean-fibre class 自动生成；
2. tail / DCT / denominator positivity 来自内禀几何量，而不是被写成假设；
3. 正例和反例都是真实 posterior measure 层面的结论。

## 本地数学成果盘点

### 1. P1/R1：主线，唯一继续投入的独立主张

现有资产：

- `P1CertifiedPhysicalAtlasTheorem.lean`：已形成 narrowed theorem class。给定
  certified physical atlas、local COV/DCT、trace、constant-observable estimates 和
  positive-live-region 后，可推出 actual posterior probability laws 与
  bounded-Lipschitz convergence。
- `certifiedStaticAtlas_*_constant_positive_live_set` 系列：把 denominator convergence、
  finite-noise evidence floor、normalized-observable quotient bound/convergence 和
  posterior-law package 接到同一个 strict-positive live set 入口。
- `P1ActualPosteriorAssembly.lean`：提供实际 numerator/denominator remainder 到
  posterior quotient convergence 的装配接口；其中
  `actualCountableHeadTail_error_bound_eventually` 已把 full actual numerator
  error 分解为 finite-head local error、countable tail bound 和 literal complement
  bound；`actualCountableHeadTail_tsum_error_bound_eventually` 进一步加入
  deterministic limit-tail 项，直接控制 full numerator 到完整 `tsum` 极限的误差；
  `limitTail_abs_le_majorant_tail` 与 `tendsto_majorant_tail_zero` 又把该
  deterministic limiting tail 降为 summable chart-limit majorant 的直接后果；
  `actualCountableHeadTail_tsum_error_bound_eventually_of_limit_majorant` 把这些
  拼成 preferred O2 numerator 接口，调用方不再需要单独提供 `hlimitTail`；
  `actualCountableNumerator_tendsto_of_head_tail_errors_majorant` 进一步把该接口
  转成 full actual numerator 收敛定理，只要求几何侧提供 finite-head local error、
  selected finite-noise tail 和 literal complement error 的趋零证明；
  `actualCountablePosteriorObservable_tendsto_of_head_tail_errors_majorant` 再把它
  与独立 denominator convergence/nonzero 校准拼成 normalized posterior observable
  收敛终点。

独立性来源：不是 coarea/Fixman 系数本身，而是把 regular/local 工具提升到
**nonproper + countable + variable-codimension + actual posterior law + sharp tail
criterion** 的统一定理。

当前硬缺口：

- 从一般 nonlinear `F` 推出 normal-bundle/coarea trace 和 physical allocation；
- 从几何量推出统一可积控制和 near-level complement decay；
- 对 variable-codimension strata 做 actual posterior law 重组；
- 对最终 theorem 做 theorem-number 级别先验文献排除。

### 2. P1/R2：escaping posterior sharpness

现有资产：

- `P1EscapingPosteriorMeasureTightness.lean` 已把 escaping 现象提升到真实
  `withDensity` probability posterior family 的 non-tightness，而不是 proxy mass。

定位：强 sharpness，不适合作为唯一主论文。它证明“每个局部分支都正常”仍不足以推出
全局 posterior convergence，因此 P1 的全局几何/tightness 条件不是装饰。

### 3. P1/R3：periodic mixed-codimension positive witness

现有资产：

- `P1PeriodicMixedCodimensionPublicationTheorem.lean` 给出非紧、周期、mixed
  codimension 的 explicit posterior-law witness。

定位：正例与验收族。它证明 P1 theorem class 非空，也能检查一般定理的每个几何假设
是否真实可产生。单例本身不足以承担主论文独立性。

## 本轮外部文献压力与机会

### Co-area correction / CoCoS

Xu et al. 2026 证明 hard PDE constraint 的正确 posterior 需要 co-area/Fixman
Jacobian，且指出 projection/guidance 类方法会采错 posterior measure：
<https://arxiv.org/abs/2606.04804>。

压力：我们不能把“coarea correction / Fixman factor 进入生成或采样”当原创。

P1 的剩余机会：CoCoS 是 regular hard-constraint / PDE inverse setting；目前没有覆盖
非紧可数 clean strata、变余维竞争、actual posterior-law 重组和 escaping sharpness。

### Constraint residual / graph posterior

Cottom--Olsson 2026 研究 equality-constrained inverse problems 中 residual posterior、
graph posterior 和 determinant-corrected targets 的差异：
<https://arxiv.org/abs/2606.09594>。

压力：unique graph、nonsingular state Jacobian、determinant correction 都已经是危险
近邻；P1 不能退化成 regular graph theorem。

P1 的剩余机会：从非唯一、非紧、可数、可变余维 fibre 的几何自动推出 posterior-law
limit；尤其不能外接 denominator 或 summable envelope。

### Manifold lifting / vanishing-noise MCMC

Au--Graham--Thiery 2023 在 JRSS B 处理 vanishing-noise posterior 近低维流形集中，并用
manifold lifting 缓解采样退化：
<https://discovery.ucl.ac.uk/id/eprint/10169057>。

压力：regular manifold posterior 和 vanishing-noise geometry 已成熟。

P1 的剩余机会：它不是采样算法，也不是单一 smooth manifold；重点是 singular value 上
多个 nonproper clean strata 的 posterior law selection 和 tail sharpness。

### Countably infinite Laplace maxima

Minea--Paltanea 2015 已研究 countably infinite global maxima 的 Laplace asymptotics：
<https://rms.unibuc.ro/bulletin/volumes/58-1/node8.html>。

压力：countable tail/remainder 本身不是新意。

P1 的剩余机会：把 countable Laplace 思想推进到 posterior law、Hausdorff/Fixman
weights、variable codimension competition、Banach/bounded-Lipschitz observables 和
真实 escaping posterior sharpness。

### Singular learning theory / RLCT

Watanabe 的 singular learning theory 使用 algebraic geometry / resolution 处理
nonidentifiable Bayesian models、posterior singularities 与 RLCT：
<https://arxiv.org/abs/2211.10049>。

压力：不能宣称“首次处理 singular posterior concentration”。

P1 的剩余机会：对象不同。我们处理 fixed-observation small-residual-noise posterior
law on specified fibres，而不是 large-sample statistical learning 的 RLCT/free energy。

### General asymptotic sets / geometric Laplace

Barbe 的 asymptotic-set integral approximation 是强背景：
<https://arxiv.org/abs/math/0312132>。Léger--Vialard 的 geometric Laplace method
提供 coordinate-invariant Laplace 近似：
<https://arxiv.org/abs/2212.04376>。

压力：局部几何 Laplace、坐标不变首项和远端渐近都已有深厚文献。

P1 的剩余机会：必须给出 actual posterior measure 的全局重组、非紧可数分支的统一
tail 机制，以及 variable-codimension selection。若最终只是假设一个 summable atlas，
就会被这些文献压成技术重述。

## 方向排序

| 排名 | 方向 | 结论 | 是否继续 |
|---|---|---|---|
| 1 | P1/R1：非紧可数变余维 posterior law | 唯一有真实独立主张机会 | 主攻 |
| 2 | P1/R2：escaping posterior non-tightness | 强 sharpness，支撑必要性 | 保留为章节 |
| 3 | P1/R3：periodic mixed-codimension witness | 强正例，支撑非空性和验收 | 保留为章节/附录 |
| 4 | regular coarea / graph posterior | 已被近邻覆盖 | 只引用，不主张 |
| 5 | dynamic plan / RLF / Brenier / generator / PDE | 先前已排除为主线 | 不重开 |
| 6 | QFUS / FlowOE predictive memory / stratified OT | 对 de novo 有解释价值，纯数学独立性弱 | 不作为纯数学主线 |

## 推荐独立主张形态

建议把目标定理写成三件套，而不是“Flow Theory”大口号：

1. **主定理**：在一个明确 nonlinear clean-fibre class 上，从内禀几何量推出
   certified physical atlas、trace/tail/DCT、denominator positivity 和 actual
   posterior-law convergence。
2. **正例**：periodic mixed-codimension witness，证明 theorem class 非空，并展示最低
   normal codimension selection。
3. **反例/sharpness**：escaping posterior non-tightness，证明没有全局
   tightness/complexity 控制时 posterior law convergence 失败。

这三件套是目前最稳的独立主张。它足够数学化，也和现有文献有清楚边界；但是否能投
高水平纯数学期刊取决于第一项能否从“conditional certified atlas theorem”推进到
“geometric class theorem”。

## 对 de novo 项目的实际意义

这个理论不会直接证明 GNINA/QED/PoseBusters 变好，但会给模型设计一个硬约束：

- 多分支 semantic graph / geometry candidates 不能在 materialization 前做坐标或
  logit 均值；
- decoder 和 controller 必须保留 branch identity、normal Gram conditioning、
  unresolved mass 和 feasibility reason；
- 未知 tail 或 branch identity 不清楚时应 abstain / re-propose，而不是强行复推理；
- 推理外工程只有在上游 semantic branch posterior 被校准时才有意义。

因此最直接的算法落点仍是：

> branch-aware posterior normalization + certificate-carrying semantic materialization。

## 下一步执行门槛

1. 对 P1/R1 写一个更窄但完整的 theorem statement：不要允许 hidden summable envelope。
2. 在 Lean 中继续消掉外接假设：优先从 positive-live-region 推 actual remainder
   package，再推进 nonlinear geometry 到 certified atlas 的桥。
3. 对 comparator 文献做 theorem-number / assumption / conclusion 表，而不是只列链接。
4. 若 O2 仍无法从几何推出 atlas/tail/denominator，则诚实降级为 conditional theorem
   + certified examples + sharpness；不继续宣称一般 P1 已完成。

## 检索记录

本轮复查日期：2026-08-06。检索只覆盖仍存活的 P1/R1 及其直接 comparator；不重复
检索已排除的 RLF/Brenier/generator/PDE 主线。

主要来源：

- Xu et al., 2026, CoCoS / co-area correction:
  <https://arxiv.org/abs/2606.04804>
- Cottom--Olsson, 2026, constraint residuals / graph posteriors:
  <https://arxiv.org/abs/2606.09594>
- Au--Graham--Thiery, 2023, manifold lifting:
  <https://discovery.ucl.ac.uk/id/eprint/10169057>
- Minea--Paltanea, 2015, countably infinite Laplace maxima:
  <https://rms.unibuc.ro/bulletin/volumes/58-1/node8.html>
- Watanabe, 2022, singular learning theory review:
  <https://arxiv.org/abs/2211.10049>
- Barbe, 2003, asymptotic sets:
  <https://arxiv.org/abs/math/0312132>
- Léger--Vialard, 2022/2023, geometric Laplace method:
  <https://arxiv.org/abs/2212.04376>
