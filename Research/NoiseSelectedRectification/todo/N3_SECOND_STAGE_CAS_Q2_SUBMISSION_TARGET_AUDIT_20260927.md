# 第二阶段投稿目标独立审计：periodic posterior 与二阶 evidence

> **后续状态（2026-09-27）：**本页保留最初以 sine 模型为核心的独立审计快照，不能用其中“profile 类定理尚未形式化”或“论文仍待写”的旧判断代表当前进度。随后 `N2ProfileClassTwoTermPositivity20260927.lean`、`N3ProfileWeightedPhysicalTwoTerm20260927.lean`、`N3ProfilePhysicalUniformBLRate20260927.lean` 等已闭合类级真实物理积分结论；独立英文工作稿现为 15 页，见 `manuscript/second_stage_periodic/main.tex`。当前投稿门槛与限制以 `SECOND_STAGE_Q2_SUBMISSION_TARGET_20260927.md`、`SECOND_STAGE_LAST_CAS_Q2_JOURNAL_VERIFICATION_20260927.md` 和 `todo.json` 为准；新增一阶修正及精确阶 BL 结论的文献优先权仍待定理级复核。

日期：2026-09-27。此文件只审计可投稿命题、文献差距与期刊门槛；不修改共享 `todo.json`、ledger 或注册文件。结论是**可形成一篇具体模型论文的定理组合，尚不能认定数学新颖性或“中科院二区”资格**。

后续增量：`N2PeriodicExplicitRarePosteriorRate20260927.lean` 已在同一真实 Gaussian posterior 下证明 explicit isolated 物理并集的稀有质量率 `Π_ε(I)/ε → A/L>0`，及每个固定 explicit cell 的对应率。该结果未改变下文关于类级别主定理、canonical allocation 或优先权的限制。

## 可如实写入论文的主定理

令 \(F(s,y)=(y\sin(\pi s),y(y-1))\)，\(E=|F|^2\)，先验为标准二维 Gaussian，且 \(\mu_\varepsilon\) 为以 \(\exp[-E/(2\varepsilon^2)]\) 加权并归一的**真实**后验。其 evidence \(Z_\varepsilon\) 满足

\[
 Z_\varepsilon=L\varepsilon+A\varepsilon^2+o(\varepsilon^2),\qquad
 L={1\over2\pi}\int_{\mathbb R^2}e^{-s^2/2}
 e^{-u^2(1+\sin^2(\pi s))/2}\,ds\,du>0,
\]

\[
 A={1\over\pi}\sum_{i\ge0}
 e^{-((\texttt{periodicIsolatedIndex}(i))^2+1)/2}>0.
\]

同一 \(\mu_\varepsilon\) 在 bounded-Lipschitz 意义下收敛到 \(y=0\) 上的概率律，其 \(s\) 边缘密度为

\[
q(s)=\frac{e^{-s^2/2}/\sqrt{1+\sin^2(\pi s)}}
 {\int_{\mathbb R}e^{-r^2/2}/\sqrt{1+\sin^2(\pi r)}\,dr}.
\]

Lean 中 evidence 结论见 `N2PeriodicExplicitFullEvidenceSecondOrder20260927.lean` 的 `explicitFullGaussianEvidence_secondOrder_remainder_tendsto_zero`，严格正性见 `N2PeriodicExplicitFullEvidenceSecondOrderPositivity20260927.lean`；真实 posterior BL 结论见 `P2NSRSPeriodicP1Calibration.lean` 的 `periodicNSRSPosteriorMeasure_boundedLipschitzConverges_ambientLimit`。这些定理各自已证明，但**尚未包装为一个联合 Lean theorem**。应在论文里直接用上述同一模型和先验写联合主张，并核实 normalization 的 \(1/(2\pi)\) 与坐标运输。后二阶系数的证明借助**独立 explicit Plane atlas** 分解真实数值 evidence；它不等于“canonical selected cells 各有该二阶系数”的定理。最新 canonical owner-incidence tube 结果也不能补出一般 NSR-S \(G_q\) Jacobian／物理尾界或 matching-scale residual-to-full-incidence localization。

`P2_PERIODIC_PROFILE_BL_PROOF.md` 另给整个 periodic simple-root \(C^3\) profile 类的 posterior BL 密度 \(q_g(s)\propto e^{-s^2/2}/\sqrt{1+g(s)^2}\) 和 isolated normalized mass \(O(\varepsilon)\) 的论文解析证明。其 Lean 支撑覆盖模型、坐标、密度、DCT 和归一代数，**未将整段 profile 类 compactness／Gaussian 集合求和论证形式化为单个全类定理**。该类结果与上面仅针对 \(g=\sin(\pi s)\) 的二阶 evidence 不应混写为“全 profile 类二阶展开”。

## 原始文献的敌意比较与精确 novelty gap

| 原始来源、核查定位 | 已覆盖的数学内容 | 对本命题的影响 |
| --- | --- | --- |
| De Bortoli–Desolneux, *On quantitative Laplace-type convergence results for some exponential probability measures*, [arXiv:2110.12922v2](https://arxiv.org/abs/2110.12922), H1/H2, Theorems 1/3 | 加权 Gibbs／后验的定量 \(W_1\) 极限，假设保证 compact zero fibre。 | 后验极限**类型已知**；其所列 coercivity 假设不直接覆盖本非紧 periodic sheet。不得把 BL 收敛本身称为新方法。 |
| Lin, *Ideal-Theoretic Strategies for Asymptotic Approximation of Marginal Likelihood Integrals*, [arXiv:1003.5338](https://arxiv.org/abs/1003.5338), Theorem 2.10；Drton–Plummer, *A Bayesian Information Criterion for Singular Models*, [arXiv:1309.0911](https://arxiv.org/abs/1309.0911), Eq. (2.6) | 高阶 Laplace／singular evidence 展开与相关学习系数已是成熟先例；Lin 的该定理以 compact semianalytic 域为前提。 | 不直接给此非紧周期、countably many isolated roots 的显式 \(A\)，但“高阶 evidence”绝非新概念。细审见 `todo/N2PeriodicFullEvidenceSecondOrderPriorityAudit20260927.md`。 |
| Ievlev, [arXiv:2608.02626v1](https://arxiv.org/abs/2608.02626), Assumptions 2.1/2.3, Theorem 3.23 与 §9 | 紧 minimum set、有限 supplied normal-cell 的分片展开；亦讨论归一 posterior 与 continuous/atom 混合。 | 结构最接近的近作之一；不能声称文献未处理 mixed law。其假设及具体结论并未直接给此 countable noncompact coefficient。 |
| Léger–Vialard, *A Geometric Laplace Method*, [DOI:10.2140/paa.2023.5.1041](https://doi.org/10.2140/paa.2023.5.1041)；Minea–Păltănea, [原刊 PDF](https://rms.unibuc.ro/bulletin/pdf/58-1/articol_7.pdf), Theorems 1–3 | 局部 Gaussian 几何系数、可数局部贡献的 summable majorant 与遗漏质量控制已有先例。 | 本证明的局部 \(\varepsilon^2\) 系数和 dominated assembly 不能单独充作 novelty。详见 `todo/N3_AFFINE_PERIODIC_SECOND_ORDER_EXACT_COMPARATOR_AUDIT_20260927.md`。 |

目前可能成立、但**未经优先权证明**的差距：在真实 Gaussian-prior 非紧 periodic mixed-codimension 模型中，把 sheet-selected 后验极限与严格正的 countable isolated-root 二阶 full-evidence 系数放在同一精确命题里，且有显式可求的 \(q,L,A\)。既有核查没有发现某篇原始文献逐字给出该模型和系数；这只能支持“model-specific exact second-order expansion”，**不能支持“首次”“一般 NSR-S 定理”或投稿已具数学创新**。投稿前要再查非紧 clean-fibre／Morse–Bott Laplace 展开、周期零集、Bayesian inverse problems 中的多阶小噪声 evidence；重点判断某一般定理是否只需代入本模型即可推出 \(A\)，并在稿件里明确与之不同的推论或方法。

## 期刊候选与“二区”核验

**决定性官方来源：**[中国科学院文献情报中心期刊分区表官网](https://www.fenqubiao.com/) 当前首页写明：“自2026年起，中国科学院文献情报中心……将不再更新与发布期刊分区表。”网站亦说明旧数据通常每年十月发布、查询须登录。故不存在可从该官方体系核实的**2026 新发布中科院二区**标签。任何期刊的 JCR Q2、商业站“2026 中科院二区”或沿用 2025 版，都不能冒充官方 2026 版。**用户已选择沿用最后发布的中科院分区表**作为本项目选刊口径；独立核验已把工作版本锁定为 **2025 升级版**，用户已确认按数学大类判定二区，但每刊 ISSN 对应的大类分区仍须查原表，见 `SECOND_STAGE_LAST_CAS_Q2_JOURNAL_VERIFICATION_20260927.md`。

| 候选（条件式排序） | 官方 scope／近期相近论文证据 | 文章类型与费用 | 2026 中科院二区 |
| --- | --- | --- | --- |
| **1. Inverse Problems**（IOP；若把 residual 后验放进明确 inverse-problem 问题） | [期刊主页](https://iopscience.iop.org/journal/0266-5611)；2024 论文 [*A posterior contraction for Bayesian inverse problems in Banach spaces*](https://doi.org/10.1088/1361-6420/ad2a03) 表明 Bayesian posterior 题材相近。当前定理缺少 inverse-problem 任务与一般可迁移结果，fit 尚弱。 | research article 具体分类、OA／订阅费用待在 IOP 官方 author guide 核实；此处不填猜测价格。 | **官方 2026 版不存在；机构口径待核。** |
| **2. Journal of Mathematical Analysis and Applications**（Elsevier；偏重可推广分析定理时） | [出版社期刊页](https://www.sciencedirect.com/journal/journal-of-mathematical-analysis-and-applications)；2025 [*Asymptotic expansions for the generalised trigonometric integral and its zeros*](https://doi.org/10.1016/j.jmaa.2025.129463) 仅是展开题材旁证，非本问题直接 comparator。官方细 scope 页面本次访问受 403／动态加载限制，fit 待复核。 | research paper 与 OA／订阅政策、实际费用待官方 author guide 核实。 | **官方 2026 版不存在；机构口径待核。** |
| **3. Statistics and Computing**（Springer；仅在增加可复用计算／形式化方法与统计意义时） | [官方 aims and scope](https://link.springer.com/journal/11222/aims-and-scope) 强调统计与计算交界；2026 [*Lower-dimensional posterior density and cluster summaries for overparameterized Bayesian models*](https://doi.org/10.1007/s11222-026-10859-z) 是 posterior 题材邻近文。仅解析 sine witness + Lean 文件的现稿 fit 偏弱。 | [官方 how to publish](https://link.springer.com/journal/11222/how-to-publish-with-us) 显示 current OA APC £2090／US$2990／€2390，并有订阅模式无 APC 的说明；**但 aims 页同时公告 2027-01-01 转全 OA，2026-07-01 起投稿若录用将适用 APC（除非 waiver）**，因此应以投稿日和官网最新条款为准。 | **官方 2026 版不存在；机构口径待核。** |

上述顺序只评估论文方向，不是录用率或二区排序。若目标是单位硬性“二区”，先取得单位可接受的**年份、版本、学科大类／小类和期刊 ISSN**清单，再用该清单筛掉不合格期刊。未拿到规则前，不应称这三刊“符合二区目标”。

## 最短剩余清单（按依赖次序）

1. **冻结 paper theorem 与模型**：只对 sine witness 主张联合 posterior BL + full evidence 正二阶；写清标准 Gaussian 归一、\(L,A,q\)、explicit atlas 是证明工具而非 canonical 逐项结论。核查 manuscript 现有表述是否误写 profile 类二阶或 generic NSR-S 结论。
2. **补最短数学增量或缩小目标**：hostile comparator 若表明现有定理只是标准 Laplace 定理的显式例题，应争取一个可迁移的 noncompact countable mixed-strata 定理（含 uniform tail 与二阶 sheet remainder 的明确假设）并给独立非 sine 例子；否则应降低期刊目标。一般 NSR-S \(G_q\) 的 Jacobian／matching-scale localization 不可用具体 explicit atlas 偷换。
3. **完整稿件证明**：逐条写出 sheet 一阶变分的可积 envelope 与奇性消去、isolated \(\varepsilon^2\) 系数的统一 summable Gaussian majorant、cemetery 的 \(o(\varepsilon^2)\)、有限噪声 posterior 与 evidence 是同一归一常数、profile 类定理仅在已完整证明的范围陈述。Lean theorem 与论文每条命题建可审读对照表。
4. **完成原始文献与投稿核验**：扩展上述 theorem-level 检索并写差异段；获取目标单位分区替代规则及候选刊官方 scope、article type、OA 条款。随后才选定“二区目标”投稿刊并写定制 cover letter。

本审计未运行新的 Lean 编译；引用的定理和已通过的 focused 编译／公理审计来自现有项目记录。期刊页面与中科院官网于 2026-09-27 检视；出版社费用、分区和 scope 在正式投稿当天须重新核实。
