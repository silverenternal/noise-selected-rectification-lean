# 数学侧成果与可主张方向再盘点（2026-08-06）

## 结论

当前最可能成功、最值得继续投入的独立数学方向仍是：

> **Noise-selected posterior laws on nonproper countably stratified fibres**  
> 非紧、可数、变余维 fibre 上的小噪声真实后验测度选择定理。

这个方向的独立性不来自 coarea/Fixman 因子，也不来自一般 flow matching。真正可能成立的主张是：在非紧可数分层、允许不同 normal codimension 竞争的非线性反问题中，真实 finite-noise posterior law 在 bounded-Lipschitz 拓扑下收敛；最低余维分支被选择；极限权重由 normal Gram/Fixman 型几何量给出；并且 escaping posterior 例子证明全局 tightness/complexity 条件不可省。

## 本地已有成果

### P1/R1：主方向，仍然存活

已有 Lean/文档资产：

- `P1PeriodicMixedCodimensionPublicationTheorem.lean`：给出非紧、周期、mixed-codimension 正例；包含真实 ambient posterior law 与 normal-rescaled law 的 bounded-Lipschitz 极限。
- `P1EscapingPosteriorMeasureTightness.lean`：把 escaping sharpness 推到真实 probability measure 的 non-tightness，而不是 proxy mass。
- `P1CertifiedPhysicalAtlasTheorem.lean`：给出目前最接近主定理骨架的 certified-atlas 条件定理；已经把 denominator convergence、eventual evidence floor、normalized-observable quotient convergence 等拆成可复用 theorem package。
- `O2P1TheoremLevelProof.md`、`O2GeneralGqPosteriorLawProof.md`：给出从局部 normal tube 到 posterior law 的手写证明路线。

目前缺口：还没有从一般 nonlinear clean fibre 自动推出 certified atlas、trace partition、constant-observable estimates、positive live base mass、near-level complement decay 和实际 numerator/denominator remainder bounds。因此现阶段不能宣称已完成宽主定理。

### P1/R2：escaping posterior sharpness，作为必要性章节

这个方向已经强，但单独太窄。它适合作为 P1 主论文里的 sharpness theorem：没有全局 tightness 或 complexity 控制时，真实 posterior family 可以逃逸，整体 posterior law convergence 失败。

### P1/R3：周期 mixed-codimension witness，作为正例与验收族

周期正例证明 P1 不是空概念：最低余维 sheet 与可数高余维 isolated branches 的竞争可以在一个具体 smooth nonlinear model 中出现。它适合用于检查 O2 的每个一般假设是否自然产生，而不是靠专门解析技巧绕过。

## 已排除或降级方向

### QFUS / Commutator-safe channel freezing

本地 `CommutatorSafeChannelFreezing/PRIOR_ART.md` 已经把 generic approximate Frobenius、order-sensitive bracket、frequency-amplitude route 降级。剩余成果主要是对 clocked expert writes 的工程解释：一阶 dwell 统计不足，二阶 signed commutator/order statistic 必须记录。纯数学上被 BCH、operator splitting、rough-path signature、Hodge/Frobenius 近似理论覆盖过多。

### FlowOE expert aggregation / predictive memory

本地 `FlowOEExpertAggregation/todo.json` 记录 N0/N1 已完成，但结论被 approximate probabilistic trace equivalence、behavioural pseudometrics、causal-state minimality、predictive rate-distortion 覆盖。可用于项目里的 router capacity curve，不应作为纯数学主线。

### Stratified chemical transport

本地 `StratifiedChemicalTransport/PRIOR_ART.md` 已将 finite branch stability 和 entropic branch wall 定位为 LP sensitivity / entropic LP calibration。它对 decoder 的软分支保留很有用，但纯数学上不足以越过 Brenier/McCann、Gangbo–McCann、stratified Monge-Kantorovich、metric twist/nonbranching 文献。

### Dynamic plan / RLF / Brenier / generator / PDE

这些方向目前只能作为背景或 de novo 解释工具。若没有比 Ambrosio–Gigli–Savaré、Ambrosio–Figalli、Brenier、RCD/OT、semigroup/generator theory 更强的精确 statement，不应重开。

## 本轮定向文献核验

只核验尚未排除的 P1/R1 方向。

| 文献方向 | 对 P1 的压力 | P1 必须避开的弱表述 |
|---|---|---|
| Co-area correction / CoCoS：Xu et al., 2026, “The Right Measure for Physics-Constrained Generation” | 已覆盖 regular PDE constraint 下正确 posterior 极限带 coarea/Fixman correction | 不能把 “coarea correction 可用于生成/采样” 当原创 |
| Constraint residual / graph posterior：Cottom–Olsson, 2026 | unique graph residual posterior 与 determinant-corrected full-space target 是最危险 comparator | 不能退化成唯一 graph、regular full-rank residual、determinant correction |
| Manifold lifting / co-area posterior：Au–Graham–Thiery, JRSS B 2023 | 覆盖 regular smooth manifold posterior sampling | 不能只说 posterior lives on a manifold |
| Countably infinite Laplace maxima：Minea–Paltanea, 2015 | 可数最大点与 tail/remainder 已有先例 | 不能把 countable Laplace tail 本身当新意 |
| Barbe asymptotic sets | 一般 asymptotic-set integral approximation 是强背景 | 不能把 summable chart envelope 写成假设后声称新颖 |
| Singular learning theory / RLCT：Watanabe 系列 | 奇异 Bayesian asymptotics 已有成熟框架 | 若进入一般 singular posterior，必须说明 small-noise fixed-observation posterior law 与 large-sample RLCT 的不同 |

已核验入口：

- <https://arxiv.org/abs/2606.04804>
- <https://arxiv.org/abs/2606.09594>
- <https://discovery.ucl.ac.uk/id/eprint/10169057>
- <https://rms.unibuc.ro/bulletin/volumes/58-1/node8.html>
- <https://arxiv.org/abs/math/0312132>
- <https://arxiv.org/abs/2211.10049>

## 最可能成功的独立主张

推荐把论文级主张收敛为一个三件套：

1. **主定理**：在一个明确、可验证、非平凡的 nonlinear clean-fibre class 上，从内禀几何量推出 certified physical atlas、trace/tail/DCT、denominator positivity，并得到 actual posterior-law convergence。
2. **正例**：periodic mixed-codimension witness，证明 theorem class 非空且确实包含非紧、可数、变余维竞争。
3. **sharpness**：escaping posterior non-tightness，证明没有 global tightness/complexity 条件时结论失败。

这条路线最有机会成功，因为它同时具备：

- Lean-certified 正例；
- 真实 posterior measure 层面的反例；
- 条件主定理骨架；
- 与现有文献可清楚区分的 statement gap。

## 成功门槛

P1/R1 只有在以下条件满足时才可作为独立可投稿数学成果：

1. 不能把 `Summable envelope`、trace、allocation、denominator positivity 作为黑箱假设；至少要从一个可审查 geometric class 推出。
2. normal Gram/Fixman 系数必须来自 frame-free 或 frame-invariant normal geometry，而不是坐标选择。
3. posterior law 必须是 actual finite-noise posterior law 的极限，不是 branchwise proxy。
4. sharpness 必须说明每个全局条件为什么不可省。
5. prior-art matrix 必须做到 theorem-number/assumption/conclusion 级别，尤其覆盖 CoCoS、Cottom–Olsson、Manifold lifting、Minea–Paltanea、Barbe、Watanabe/SLT。

## 对 de novo 侧的意义

这个数学方向不会直接证明 GNINA、QED 或 PoseBusters 提升。但它给模型与推理侧一个强约束：

- 多分支候选不能在 materialization 前做坐标或 logits 均值；
- decoder 应显式保留 branch identity；
- 分支权重需要记录 normal Gram conditioning、unresolved mass、feasibility reason；
- unresolved mass 或 branch identity 不清楚时，controller 应 abstain/re-propose，而不是硬复推理；
- 这解释了为什么上游 materialization/semantic decoder 不稳时，下游指标很难靠 post-hoc reflow 完全救回来。

因此，对项目最直接的算法落点是 **branch-aware posterior normalization + certificate-carrying semantic materialization**。

## 优先级

1. P1/R1：继续主攻，唯一主投稿路线。
2. P1/R2：保留为 sharpness，不单独扩写。
3. P1/R3：保留为 positive witness 和 O2 假设验收。
4. QFUS、FlowOE predictive memory、Stratified OT：保留为项目机制解释，不作为纯数学主线。

