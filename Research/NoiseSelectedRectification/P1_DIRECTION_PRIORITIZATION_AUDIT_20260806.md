# 数学侧成果盘点与独立方向优先级审查（2026-08-06）

## 结论

当前最值得继续押注的独立数学方向仍然是 **P1：非紧、可数、变余维 fibre 上的小高斯残差噪声后验极限定理**。

更精确地说，最有机会形成可独立主张的命题是：

> 对非线性反问题 `F(x)=y+εW`，当零纤维 `F⁻¹(y)` 是非紧、可数、clean 且允许不同 normal codimension 的分层集合时，证明真实 finite-noise posterior law 在 bounded-Lipschitz 拓扑下收敛；最低余维分支被选择；极限权重由 normal Gram/Fixman 型系数给出；并给出 escaping posterior 反例说明全局 tightness/几何复杂度条件不可省。

这个方向不是“重新证明 flow matching”，也不是 coarea/Fixman 因子本身。它的可发表点只来自组合缺口：**actual posterior law + nonproper countable stratification + variable codimension competition + derived tail/DCT + sharp non-tightness obstruction**。

## 已经做出的可独立成果

### 1. 真实 escaping posterior 非 tight sharpness

`P1EscapingPosteriorMeasureTightness.lean` 及相关文件已经把逃逸例子推进到真实概率测度层：不是符号上的 branch mass，而是 `withDensity` 后验概率族在 Mathlib tightness 意义下非 tight。

这说明一个关键事实：即便每个局部分支 clean、局部 Laplace 展开正常，也不能推出整体 posterior tightness。因此 P1 的全局几何条件不是审稿人眼中的“技术多余条件”，而是必要防线。

限制：这个 sharpness 单独太窄，Minea--Paltanea 的 countably many maxima Laplace 结果已经说明可数极值会产生剩余/尾项。它更适合作为 P1 主定理的 sharpness section，而不是单独主论文。

### 2. 周期 mixed-codimension 正例

`P1PeriodicMixedCodimensionPublicationTheorem.lean` 已经把周期 mixed-codimension witness 收束为稳定入口：

- 零纤维由一个非紧 codimension-one sheet 与可数 codimension-two isolated branches 组成；
- 实际有限噪声后验在 sheet normal tube 外质量消失；
- collapsed normal-rescaled law 与原 ambient posterior law 都有 bounded-Lipschitz 极限；
- finite 与 limiting objects 都是概率测度；
- 附带 escaping non-tight sharpness package。

它证明 P1 现象非空、非概念炒作。但它仍是一个 explicit witness，不足以单独支撑宽主张。

### 3. Certified physical atlas 条件定理类

`P1CertifiedPhysicalAtlasTheorem.lean` 是目前最像“论文主定理骨架”的 Lean 文件。它已经证明：

- 如果给定 certified physical atlas、局部 COV/DCT、trace reassembly、denominator calibration 等输入，则真实 pushed posterior probability law 收敛；
- atlas tail 与 literal complement decay 可由单一 atlas certificate 推出；
- static atlas 下不再需要外部重复提供 allocation；
- constant-one observable 的 reassembly 可推出 denominator convergence；
- 分母正性进一步可由非负且正 support measure 的 constant base coefficient 推出。

这个成果很重要，因为它把以前“假设一堆 Summable envelope/denominator”的弱路线压缩成更干净的 theorem class。

限制：它仍没有从一般 nonlinear clean fibre 自动构造 atlas、trace、incidence、constant-observable inputs 和 positive-support base mass。O2 的真实缺口就在这里。

## 候选方向逐项审查

| 方向 | 当前状态 | 外部覆盖风险 | 独立主张机会 | 处理策略 |
|---|---|---|---|---|
| P1/R1：非紧可数变余维 posterior law | 唯一主线 | regular coarea、graph residual、stratified Laplace 都构成强压力 | 中等但真实 | 继续推进，必须从 `F` 的几何推出 atlas/tail/DCT/denominator |
| P1/R2：escaping posterior non-tightness | sharpness 已强 | countable maxima Laplace 已有相邻结果 | 单独偏窄 | 作为 P1 必要性和失败模式，不单独扩成主论文 |
| P1/R3：周期 mixed-codim witness | 正例已强 | 单例通常不足以成为宽论文 | 作为附录/测试族较强 | 用来验证一般 P1 的每个假设是否可由几何推出 |
| P2：dependent Gaussian self-coupling rate | 已被降级/parked | rectified flow、stochastic interpolant、Gaussian interpolation 文献压力大 | 暂不作为主线 | 只有拿到新的 sharp rate/classification 才能重启 |
| Dynamic plan/RLF/Brenier/generator/PDE | 已排除为主张 | AGS、Ambrosio--Figalli、Brenier、AHT、semigroup theory 覆盖强 | 目前无主张空间 | 保留为背景和 de novo 解释工具，不再消耗证明预算 |

## 本轮定向文献核验

本轮只复查尚未排除方向的覆盖风险，不重复搜索已经 kill 的 dynamic/RLF/Brenier/generator 路线。

### CoCoS / co-area correction sampling

Xu et al. 2026 指出 hard PDE constraint 的正确 posterior 极限带 co-area/Fixman Jacobian 因子，并提出 CoCoS 采样器。这个结果直接覆盖“coarea correction 能进入生成/采样流程”这一叙事，所以我们不能把 Fixman 因子或约束采样校正当原创。

但它主要针对 regular constraint / full-rank Jacobian 的后验校正，不给出非紧、可数、变余维 fibre 的 actual posterior law，也没有 escaping non-tightness sharpness。因此它压缩了 P1 的表述空间，但没有直接消灭 P1。

来源：<https://arxiv.org/abs/2606.04804>

### Cottom--Olsson Gaussian residual posterior limit

Cottom--Olsson 2026 证明 full-space Gaussian residual penalty 与 reduced/graph posterior 一般不等价，并给出 determinant correction。其核心假设包含 unique solution graph 与 nonsingular state Jacobian。

这对我们是最危险的 comparator 之一：如果 P1 最后只是 graph residual penalty + determinant correction，那就被覆盖。P1 必须严格超出它：不能是唯一 graph，不能是固定 full-rank manifold，不能把 outside-tube/DCT/denominator 作为黑箱假设。

来源：<https://arxiv.org/abs/2606.09594>

### Manifold lifting / co-area posterior

Au--Graham--Thiery 的 manifold lifting 处理 vanishing-noise regime 下的 manifold-supported posterior sampling，核心仍是 regular manifold 上的 co-area posterior。

它覆盖 regular smooth constraint manifold 的采样与 lift 叙事。P1 的差异必须是 singular value、可数非紧分支、变余维竞争和 actual law convergence，而不是“把 posterior 放在 manifold 上”。

来源：<https://discovery.ucl.ac.uk/id/eprint/10169057>

### Countably infinite Laplace maxima

Minea--Paltanea 2015 研究 countably infinite global maximum points 的 Laplace 方法，说明可数极值集合会带来非平凡 tail/remainder 行为。

这支持我们 sharpness 的必要性，但也阻止我们把“可数 Laplace 有尾项”当作新发现。P1 需要把该思想提升到 posterior law、clean strata、normal Gram mixture、variable codimension 和 escaping probability measure。

来源：<https://rms.unibuc.ro/bulletin/volumes/58-1/node8.html>

### Barbe asymptotic sets

Barbe 的 asymptotic-set 积分理论是另一个强 comparator。它覆盖一般渐近集合上的积分近似框架，并有 dominating-manifold/tail 类型条件。

目前没有确认它直接推出我们的 exact posterior-law theorem；但投稿前必须做 theorem-number 级 hostile reading。P1 不能只因为 Barbe 没用我们的术语就宣称新颖。

来源：<https://arxiv.org/abs/math/0312132>

### Singular learning theory / RLCT

Watanabe 的 singular learning theory 用 resolution/RLCT 描述奇异统计模型的大样本 Bayesian asymptotics。它与我们的问题相近，但对象不同：SLT 主要是 large-sample learning 与 renormalized posterior；P1 是固定观测、小残差噪声、原始 finite-noise posterior law。

SLT 是背景和定位对象，不直接覆盖 P1；但如果我们尝试进入一般奇异后验理论，必须说明为什么不用 resolution/RLCT 语言也能给出更适合本问题的 law-level 定理。

来源：<https://arxiv.org/abs/2211.10049>

## 最有可能成功的独立方向

最优路线不是再扩大成“Flow Theory”，而是收窄为：

> **Noise-selected posterior laws on nonproper countably stratified fibres.**

可发表主张应由三部分构成：

1. **主定理**：在一个窄但非平凡的 nonlinear clean-fibre class 上，从内禀几何量推出 certified physical atlas、tail/DCT、trace、denominator positivity，并得到 actual posterior-law convergence。
2. **正例**：周期 mixed-codimension witness，证明定理类非空，且真正包含非紧、可数、变余维竞争。
3. **sharpness**：escaping posterior non-tightness，证明没有全局几何/tightness 条件时结论失败。

这条路线的成功概率高于其它数学方向，因为它已经有 Lean-certified witness、sharpness 和 conditional theorem class；同时它和现有文献之间有清楚的 statement-level 缺口。

## 当前最大风险

1. **如果 O2 只能停在 certified-atlas conditional theorem**，文章会降级为“条件定理 + 形式化正反例”，仍有价值，但主张宽度不足。
2. **如果 `G_q` / tail / DCT 仍作为 Summable envelope 假设出现**，会被审稿人视为 Tannery/DCT 包装。
3. **如果 denominator convergence 不能由 constant-one observable 的同一套 reassembly 推出**，证明结构会显得人为。
4. **如果 allocation/trace/incidence 作为不可解释的 Prop 输入**，主系数可信度不足。
5. **如果没有 theorem-number 级 prior-art table**，很容易被 CoCoS、Cottom--Olsson、Barbe 或 regular coarea 文献打穿。

## 下一步建议

按收益优先级排序：

1. **O2 主攻：从一个明确 nonlinear fibre class 构造 certified physical atlas。** 不追求任意 clean fibre；先定义一个足够宽、可审查、可验证的类。
2. **证明 support-mass denominator margin。** 已有正 support mass 推分母正性；下一步应推出小噪声 evidence 最终正下界，方便 posterior quotient 包装。
3. **把 periodic witness 用作 O2 假设逐项验收表。** 每个一般定理假设都必须能在 witness 中自然实例化，不能靠专门解析技巧绕过去。
4. **扩充 hostile novelty matrix 到 theorem-number 级。** 最少覆盖 CoCoS、Cottom--Olsson、Manifold lifting、Minea--Paltanea、Barbe、Watanabe/SLT。
5. **把 de novo 侧应用降级为算法启发而非数学保证。** 数学成果给我们的实际设计约束是 branch-aware posterior normalization、禁止 incompatible branch mean、记录 unresolved mass 和 normal Gram conditioning。

## 对 de novo 侧的直接意义

P1 不直接证明 GNINA、QED 或 PoseBusters 会提升，但它能给当前 de novo 架构一个更硬的原则：

- 多分支图/几何候选不能在 materialization 前做 logit/坐标均值；
- 应保留 branch identity，并对每个 branch 计算可解释权重；
- normal Gram、最小正奇异值、未枚举分支质量、decoder feasibility 必须分别记录；
- 当 unresolved mass 或 branch identity 不清楚时，controller 应 abstain 或重采样，而不是把 posterior mean 交给 decoder；
- 这能解释为什么上游 materialization/semantic decoder 不稳时，下游 GNINA/QED/PoseBusters 很难靠复推理救回来。

因此，数学侧最有用的落地不是“证明模型一定好”，而是把推理/decoder 从均值式连续状态改成 branch-aware、certificate-carrying 的机制。

## 最终判断

当前数学侧已经有真实成果，不是纯概念：

- 有 Lean-certified 正例；
- 有真实 posterior probability non-tightness sharpness；
- 有 narrowed certified-atlas theorem class；
- 有明确 prior-art kill criteria；
- 有对 de novo 推理结构有实际约束的算法含义。

但还没有完成可投稿的宽主定理。最可能成功的独立方向是 P1/R1，且必须以“非紧可数分层小噪声后验极限定理”为中心推进；R2/R3 服务于它，其余已排除方向不再作为主张消耗预算。

