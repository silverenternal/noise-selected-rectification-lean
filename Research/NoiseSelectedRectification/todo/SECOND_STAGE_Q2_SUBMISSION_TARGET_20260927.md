# 第二阶段明确投稿目标（2026-09-27）

## 拟投论文的数学主线

暂定题目：**Two-scale small-noise asymptotics on noncompact mixed-codimension zero fibres**。
目标是面向中科院二区数学期刊的一篇**第二阶段独立论文**，不把上一阶段
QTDS 转投稿计入本论文。用户已确认选刊**沿用最后发布的中科院分区表**；
工作口径已据官网停更公告和机构发布页锁定为**2025 年升级版**；用户
进一步确认按该版**数学大类二区**考核，以期刊 ISSN 对应原表行逐刊核验。
中科院分区表官网公告自 2026 年起不再更新发布，因此不称任何期刊具有
“官方 2026 中科院二区”新分区。候选期刊的二区资格仍需取得可核查的
2025 版逐刊原始记录后确定。

**目标稿件的验收形式：**一篇可直接送审的英文研究论文，主命题是下述
类级别两项定理及其后验推论，sine 与 `sin+sin³` 两个 periodic 模型逐项
验证所有假设并给出可计算的正系数；正文给出自足证明，Lean 作为独立核验。投稿候选以
`JMAA`（分析定理契合时）、`Asymptotic Analysis`（渐近分析范围契合时）
和 `Inverse Problems`（明确逆问题表述时）为条件式 shortlist；只有
2025 升级版逐刊确认为二区且官网 scope 通过，才冻结
首选期刊。候选次序不是当前的分区认证或录用预测。

**时间检查点：2026-10-04。** 届时交付一份带定理—Lean 对照、完整证明、
原始文献差异表和最后发布版分区核验的可审读英文稿。只有下列全部证明与
审稿门槛通过，才标记“可投”；若数学门槛仍未闭合，交付明确的未证命题
和现有具体模型论文的可投稿性评估，不以日期替代证明。

论文主定理目标应同时包含以下三层，且全部作用于真实 Gaussian prior、真实
likelihood 与同一套明确的物理分配：

1. **可复用的非紧混合余维两项 Laplace 定理。** 投稿首个完整几何类明确取
   `F_g(s,y)=(y g(s),y(y-1))` 的周期 `C³` finite-simple-root profiles；
   其非紧 sheet 秩 `q=1`、可数孤立根秩 `q+1=2`。从可检验的根目录、
   横向导数下界、周期性与物理 Gaussian prior 推出局部 normal form、
   可数支配、物理 cemetery 和第一变分积分条件，进而得到
   `E_g(ε)=L_g ε+A_g ε²+o(ε²)`，其中 `L_g>0`、
   `A_g=\sum_{r,n}e^{-((r+nP)^2+1)/2}/|g'(r)|>0`；周期 profile 的
   片层一阶变分因奇性消去为零。定理的条件要由
   `F_g` 的可检验几何给出，不能仅重命名所需结论。任意秩 `q` 的分析
   合成作为方法中间件，不冒充已证的任意非线性 `F` 几何定理。
2. **后验的稀有分支修正。** 对孤立层物理并集 `I`，证明真实 posterior
   `Π_ε(I)/ε → A_{\mathrm{iso}}/L`（`A_{\mathrm{iso}}=\sum_i a_i`，在
   `q=1` 的模型中），并说明主片层的后验极限与这一
   一阶稀有质量如何兼容。此处必须使用同一物理分配，不用另一套 cell 的
   系数代换。
3. **至少两个完全核验的非紧、可数、混合余维实例。** sine periodic
   与非 sine 横向非退化 `g=sin+sin³` 模型都应实例化上述抽象定理；
   affine 零纤维和独立平坦球源模型用于
   校准必要假设、分配边界及反例，不把它们单独当作创新主张。

## 已证明的核心证据

- `N2PeriodicExplicitFullEvidenceSecondOrder20260927` 已证明真实 periodic
  Gaussian-prior full evidence 的两项展开；
  `N2PeriodicExplicitFullEvidenceSecondOrderPositivity20260927` 已证明
  `L>0`、`A>0`。展开使用的是**明确的 physical Plane atlas**，没有声称
  它等于 opaque canonical near-level selected allocation。
- `N2PeriodicExplicitIsolatedAggregateSecondOrder20260927` 已证明所有孤立
  cells 的真实 likelihood 在 `ε²` 尺度可数交换；
  `N2PeriodicExplicitSheetSecondOrderAtoms20260927` 已证明 sheet 在扣掉
  一阶主项后是 `o(ε²)`。
- `N2AffineZeroCoverLimitMixture20260927` 已给出另一个非紧可数分配的
  同格系数守恒与真实 posterior BL 极限，但 affine posterior 本身可直接
  因式分解，应作方法校准，不作首创性依据。
- `N2GenericCanonicalCurvedTwoScaleTail20260927` 已给出真实 canonical
  selected allocation 的条件化物理尾界；其 retraction、chart Jacobian
  domination、normal small-ball 和 tangent tightness 仍是明列条件，
  **不是**从一般 `G_q` 自动推出的通用 NSR-S 定理。
- `N2PeriodicCanonicalBallProjection20260927` 与
  `N2PeriodicCanonicalBallTailConsumer20260927` 已对原 periodic canonical
  selected cells 证明匹配尺度低残差定位，并把 owner 邻域收费合成任意小的
  normalized selected-tail likelihood；最终定理仍以
  `HasCanonicalNearLevelNonescape` 为前提，而当前 literal periodic `F`
  尚未无条件导出该前提，因此不把它算作无条件 canonical 尾部结论。
- `N2GenericTwoTermPhysicalAllocation20260927` 已证明任意整数 `q` 的
  同一物理分割下 chart DCT、可数 dominated limit 与 cemetery 的条件式
  两项合成；`N2PeriodicGenericTwoTermInstance20260927` 接入物理分割层，
  `N2PeriodicExplicitStrongChartCriterionInstance20260927` 又逐项接入最强
  chart-DCT/series 判据，并导出原精确 `L,A` 公式。该判据仍把 chart
  恒等式和可积支配作为一般类前提，不等于从一般 `F` 几何推出它们。
- `N2GenericRarePosteriorPhysicalAllocation20260927` 已在同一物理分割、
  真 Bayes numerator/evidence 恒等式与 `L>0` 的条件下，证明任意 `q` 的
  `Π_ε(I)/ε → A_{\mathrm{iso}}/L`，并有条件式 chart-DCT/series 入口。
  它是可复用的分析推论；一般非线性 `F` 的几何验证未完成，下面的
  `PeriodicSimpleRootProfile` 类已经给出一条独立完整实例化。
- `N2ProfileClassRarePosteriorRate20260927` 已对每个
  `PeriodicSimpleRootProfile` 定义全平面 Gaussian likelihood 归一的真实
  Bayes 根盒并集概率，证明完整 evidence 最终正、精确事件比值及
  `Π_{g,ε}(I_ρ)/ε→A_g/L_g>0`。新增
  `N2ProfileClassSingleRootRarePosterior20260927` 在**同一几何半径**同时
  证明每个固定根盒 `Π_{g,ε}(C_i)/ε→a_i/L_g>0`。这不是全 posterior
  测度的二阶展开，也不涉及 canonical cells 等同。
- `N2PeriodicPerturbedFullEvidenceSecondOrder20260927` 已对非 sine 横向
  非退化 profile `g(t)=sin(πt)+sin³(πt)` 的真实 Gaussian-prior full
  evidence 证明 `E_g(ε)=L_g ε+A ε²+o(ε²)`，且 `L_g,A>0`。
  `N2PeriodicPerturbedProfileIsolatedAtoms20260927`、
  `N2PeriodicPerturbedPhysicalEvidence20260927` 和
  `N2PeriodicPerturbedSheetSecondOrder20260927` 分别给可数孤立格、真实
  物理换元/cemetery、sheet 的二阶余项。两个正例均已完整，且下述一般
  profile 类级别的 `F`-side 定理已经闭合。
- `N3CubicPeriodicDegeneracy20260927` 给出非 sine 退化反例
  `F_3(s,y)=(y sin³(πs),y(y-1))`：同样有非紧 sheet 和可数孤立零点，
  但孤立根横向导数退化；一个与 sheet 不交的真实 Gaussian 物理矩形质量
  在 `ε=t³` 时至少为正数乘 `t⁴=ε^(4/3)`，故该格质量除以 `ε²`
  发散。这严格说明统一孤立格 `ε²` 系数要求横向非退化；它尚不否定
  整体 full evidence 的某种其他展开。
- `N2ProfileClassFGeometry20260927` 已从周期 simple-root profile 的
  字面 `F_g` 条件推出全整数根共用的强制性半径、物理 isolated energy
  下界和重标度 Gaussian 主控，也证明全类 sheet 重标度核的可积主控与
  一阶 DCT。`N2ProfileClassPhysicalCemetery20260927` 又从同一 profile
  条件（有限根 catalogue、周期性与紧性）推出物理 root boxes 外的统一
  residual gap、真实三块积分恒等式与 cemetery `o(ε²)`，未把 gap 留作
  外加假设。`N2ProfileClassSheetSecondOrder20260927` 进一步证明全类
  真实物理 open sheet 管道质量 `L_g ε+o(ε²)`，含差商主控与奇变分消去。
  这些是类级别几何的实质原子；可数 isolated 的统一主控交换与
  完整类级两项展开已经由下述模块闭合。
- `N2ProfileRootBoxCountableReassembly20260927` 已证明全周期根盒有共同
  半径、可测两两不交，并对任意可积函数证明真实并集积分等于可数单盒
  积分。`N2ProfileClassIsolatedPhysicalCOV20260927` 已给每个根盒的真实
  Gaussian-prior 换元，`N2ProfileClassIsolatedAtoms20260927` 已给单根
  极限、正确导数系数及根位置 Gaussian 级数可和；
  `N2ProfileClassIsolatedSeries20260927` 已在这些几何条件下证明**真实
  root-box union** 的质量除以 `ε²` 收敛到显式系数级数。
  `N2ProfileClassFullEvidenceConsumer20260927` 在同一物理分割上
  证明真实 full evidence 的两项条件结论；
  `N2ProfileClassFullEvidenceFromGeometry20260927` 已证明同半径 root-box
  union 与 Gaussian density 的精确桥，并从字面 profile 几何给出其
  `hroot`。`N2ProfileClassTwoTermPositivity20260927` 因而已证明任意
  `PeriodicSimpleRootProfile` 的**无额外前提**真实 full evidence 展开
  `E_g(ε)=L_g ε+A_g ε²+o(ε²)`，以及 `L_g,A_g>0`；target build 与
  trusted-boundary 均通过。这里的“无额外前提”是相对该明确 profile
  结构，不是任意非线性 `F`。
- `N3ProfileClassPhysicalPosteriorBL20260927` 已对整个 profile 类的
  真实全平面 Gaussian posterior 证明单位有界连续、尤其单位
  bounded-Lipschitz 测试下的极限；极限在物理零片层 `y=0`，密度为
  `e^{-s²/2}/(sqrt(2π)L_g sqrt(1+g(s)²))`，并在 Lean 中证明积分为 1。
  这仍不是任意非线性 `F` 的 NSR-S canonical selected-allocation 定理。
- `N3ProfileRootUnionConditionalAtomicLaw20260927` 已对同一 profile 类
  的真实后验在物理根盒并集上条件化，证明对单位 bounded-Lipschitz 测试
  收敛到可数原子混合 `Σ_i(a_i/A_g)δ_(r_i,1)`，其中权重严格为正且和为 1。
  它与无条件 sheet 极限共享真实 Gaussian likelihood，并用同一根盒
  几何主控；不声称根盒等于 canonical selected cells。
- `N3ProfileRootLabelTotalVariation20260927` 进一步证明同一半径下离散
  root-label 条件概率按 `ℓ¹` 收敛到 `a_i/A_g`，并与前述 BL 原子律同时成立。
  这是**离散标签分布**的总变差，不是正噪声连续物理 posterior 到原子
  测度的总变差。
- `N3ProfileWeightedPhysicalTwoTerm20260927` 已在真实全平面 Gaussian
  posterior 上证明带权分子 `εL_f+ε²B_f+o(ε²)` 与期望的一阶修正，测试函数
  要有有界连续法向导数迹及全局法向 Lipschitz 控制。其切向特例对每个有界
  连续 `φ(s)` 给出显式 signed 一阶修正；这是逐测试函数极限，不是缩放
  后边缘分布的总变差收敛。`N3ProfileRootUnionPositiveMass20260927` 还证明
  物理根盒并集在任意正噪声下的条件分母严格为正。
- `N3ProfilePhysicalSharpBLWitness20260927` 给出显式 unit-BL 测试
  `arctan(y)/2`，其真实 posterior 期望除以 `ε` 收敛到正的
  `πA_g/(8L_g)`。`N3ProfilePhysicalUniformBLRate20260927` 进一步以真实
  物理分割、统一 sheet 差商主控和 full evidence 下界证明对**所有** unit-BL
  测试同时成立的 `K_g ε` 上界；两者合成 dual BL 距离的精确阶
  `Θ(ε)`。没有声称其最优常数或 `W₁` 速率。
- `manuscript/second_stage_periodic/main.tex` 已组成独立英文草稿，
  当前最新 PDF 为 20 页，包含摘要、引言、已证类级主定理、真实全后验极限、根盒条件原子极限及同半径稀有率、两个正例、
  带权一阶修正、切向 signed corollary、dual BL 精确 `Θ(ε)` 速率、cubic 退化反例、保守原始文献比较、
  局限和参考文献。2026-10-08 加入 Tierney--Kadane (1986) 的标量后验矩 Laplace 先例及明确的有限范围比较；两遍 `pdflatex` 成功，第二遍无未解析引用或交叉引用警告，只有参考文献处两个非致命 `Underfull \\hbox` 排版提示。
  投稿前仍需最终编辑审读、广义非紧优先权筛查、作者/单位/通讯信息、目标期刊定制与 2025 数学大类二区逐刊认证。

**2026-09-27 增量：**稿件现明确证明切向 signed 一阶修正**不能**在总变差中收敛：整个可数根集上有固定的 `A_g/L_g>0` 差距。`N3ProfileTangentialSignedTVObstruction20260927.lean` 已把真实归一化后验及相应带符号测度的根集评价接起来，`N3ProfileTangentialVariationLower20260927.lean` 进一步形式化完整变差质量下界。`N3ProfileTangentialCorrectionMassZero20260927.lean` 检查该修正总质量为零；`N3ProfileAmbientTVBoundary20260927.lean` 证明全平面真后验与零厚度 sheet 极限的概率 TV 距离恒为 1，并保持同一两测度的 BL 收敛。稿件现为 16 页。有限 sheet 候选的有限平移窗有原 canonical 完整证书共同半径；整套**未截断**的原 isolated least-grid 源球可数并及实际 isolated 标签 selected 子并已有真实 Gaussian likelihood `O(ε²)` 上界，且后者在真实 full posterior 下有明确 `Cε` 概率上界（保留 allocation 构造的 `hnonescape` 参数），见 `todo/N1_PERIODIC_FINITE_WINDOW_ACTUAL_CERTIFICATE_EVIDENCE_20260927.md`、`todo/N2PeriodicOriginalIsolatedFullSourceLikelihoodBlueprint20260927.md`、`todo/N2PeriodicOriginalSelectedIsolatedPosteriorRateBlueprint20260927.md`。`N1PeriodicCanonicalComplementPosteriorVanishing20260927.lean` 另无条件证明原 canonical region 补集的真实后验质量趋零、未归一质量为 `o(ε)`；这不等于统一 nonescape 或 `o(ε²)`。同 cell `G_q` 与完整 selected-cell 重组仍未闭合。新增一阶修正与 BL 速率的定理级文献筛查见 `todo/N3_PROFILE_POSTERIOR_FIRST_VARIATION_BL_PRIORITY_AUDIT_20260927.md`：速率类型及混合分层后验已有先例；历史首创仍未核实。

**同日进一步闭合：**`N3ProfileRootConditionalTVBoundary20260927.lean` 在原同一物理根盒并集上证明真实条件后验与系数加权原子极限的概率 TV 距离恒为 1，明确区分物理测度 TV 与已证离散标签 `ℓ¹` 收敛。N1 原选中源与其平移像仅得到逐点正半径重叠；统一重叠半径仍 open。N2 原 selected sheet cell 的水平投影已归属某个更早实际 sheet owner，并已形式化按 owner 分片的逐 cell／可数积分重组；像空间统一重叠次数和共同 `G_q` 密度主控尚未闭合。参见最新 `05_execution_ledger.md`。

## 投稿前必须补齐的证明与审稿门槛

1. **类级 evidence 主定理（已完成；论文数学对照已做）。**
   `PeriodicSimpleRootProfile` 的字面 `F_g` 几何已推出 sheet、可数
   isolated union、cemetery 的全部真实积分条件，并组成上述两项定理；
   横向非退化必要性反例和第二个非 sine 正例亦已证。论文公式、根标签、
   半径选择与 Lean 陈述已做独立数学对照；不能扩大为任意 `F`。
2. **后验稀有质量定理（类级与具体实例已完成；论文数学对照已做）。**
   `N2PeriodicExplicitRarePosteriorRate20260927.lean` 对真实 posterior 和
   explicit isolated 物理并集证明 `Π_ε(I)/ε → A/L>0`，并给每个固定孤立
   cell 的对应极限；上述一般 `q` 分配定理给出同分配的条件推论。它们不
   声称 canonical selected allocation 逐格公式，也不是完整的二阶
   posterior 测度展开。profile 类同一物理根盒的真 Bayes 稀有率现已证；
   论文中的事件集合、共同半径与 Lean 声明已独立核对。
   类级真实物理后验的一阶极限及显式归一化 sheet 密度也已 Lean 证明；
   其论文证明已经加入草稿并作主要定理数学核对；投稿版完整编辑复核仍需做。
3. **范围与优先权核验（未完成）。** 对最终的**类级别定理**查公开原始
   来源，并将假设、结论、非紧性、可数层与二阶 posterior 修正逐项对照。
   当前 `N2PeriodicFullEvidenceSecondOrderPriorityAudit20260927.md` 只支持
   “已核验的有限来源未给该具体系数”，不支持“首创”。
   `N3_PROFILE_CLASS_SECOND_ORDER_PRIMARY_PRIORITY_AUDIT_20260927.md` 已对
   Ievlev、Lin、Léger–Vialard、Minea–Păltănea 做 theorem-level 对照；
   一般 noncompact clean-minimum 定理的截断适用性仍需排查。
4. **论文成稿与复核（16 页完整草稿及主要定理独立数学核对已完成，投稿版复核未完成）。**
   自足证明、主定理、实例、条件必要性、前人比较、局限和参考文献已写入；
   最新全库构建与可信边界通过。仍需最终编辑审读、精确优先权结论、
   图表/引用和目标期刊格式检查。
5. **期刊门槛（2025 升级版已定，逐刊待核）。** 用户已确认沿用最后
   发布版本；已确认工作版本为 2025 升级版、候选刊印刷 ISSN。须取得
   原表逐刊记录并按已确认的**数学大类**筛选，再核对拟投期刊的二区
   资格、主题范围、版面及作者指南。分区表官网已公告
   2026 年起不再更新发布；不根据 JCR 四分位推断中科院分区，也不
   承诺录用。官网核验入口：<https://www.fenqubiao.com/>。独立选刊与
   文献审计见 `N3_SECOND_STAGE_CAS_Q2_SUBMISSION_TARGET_AUDIT_20260927.md`，
   版本与逐刊核验见 `SECOND_STAGE_LAST_CAS_Q2_JOURNAL_VERIFICATION_20260927.md`。
   2026-10-08 的 Fudan 2025.06 数学二区链接清单将 *Inverse Problems*
   列在应用数学二区，但并非正式 CAS 原表；IOP 官方 scope 另要求理论稿
   说明应用潜力和实质原创进展。因此它仅保留为条件候选，待原表逐刊
   ISSN 行认证，并补强稿件的逆问题应用动机后才可冻结。

**2026-10-08 期刊决定（暂定）：** 根据用户新增硬条件“中科院数学大类
2025 升级版二区、IF>3、工作相近”，当前唯一优先工作候选选为
*Applied Mathematics and Computation* (print ISSN 0096-3003; online ISSN
1873-5649)。Elsevier 官方 Insights 当前显示 IF 3.2；Clarivate 说明
2026 JCR（2026-06-17 发布）反映 2025 数据。两个非官方分区数据库均列其
2025 数学大类二区及 2025 IF 3.2，但 CAS 原始逐刊行尚未获得，因此这只是
**有较强交叉佐证的暂定选择，不是已官方认证的定刊**。

主题契合的正证据是 AMC 官方 scope 涵盖应用数学并发表算法分析/数值结果，
且 2024 年发表了 López–Pagola–Palacios 的 “A generalization of the
Laplace's method for integrals” (DOI 10.1016/j.amc.2024.128987)，这是直接的
Laplace 渐近主题先例。主要风险是当前 20 页稿以严格分析证明为主、几乎没有
计算数值内容；投稿前建议为既有 sine 与 `sin+sin^3` 例子添加可复现的数值
核验（两项 evidence 渐近、posterior rare-mass scaling 与误差图/表），但不能
把数值图包装为定理证明。若作者不愿加入应用/计算展示，则 AMC 的 scope fit
会变弱，应再评估而不是为迎合期刊虚构应用。

*Mathematics and Computers in Simulation* (print 0378-4754, online 1872-7166)
作为 IF 4.0 / 2025 数学二区的低优先备选；其官方范围明显偏 system modelling、
simulation 和 scientific computation，对当前 proof-only 稿的契合度低于 AMC。
完整期刊核验及来源记录见 `SECOND_STAGE_LAST_CAS_Q2_JOURNAL_VERIFICATION_20260927.md`。

**2026-10-08 可完成的优先权核查增量：** Hwang (1980) 并非缺少原文：已
从保存在项目记录中的六页原始扫描（SHA-256
`b31a4ce8bbe48cfe628ebbf5e7e41889925b4ebb0bbddf102bed1ded07c61ecf`）完成
定理页核对。其 Theorem 2.1 为有限非退化极小点；Theorem 3.1 为有限个紧
致光滑分支并给普通弱收敛。Tierney--Kadane (1986) 原文现也已取得并读到
Section 2 与 Appendix：双 Laplace ratio、首阶积分误差抵消及相对
`O(n^{-2})` 的正函数 scalar posterior-moment 近似属于既有结果；稿件已加
有界比较，未把它说成对当前非紧 sheet 加可数孤立点模型的直接定理。
Theorem 2.1 / 3.1 和该标量后验矩结果的范围边界可关闭，但更一般的非紧
Morse--Bott/clean-minimum、可数支路加可积尾项定理审查仍未穷尽，故整个
历史优先权仍未认证。2026-10-08 对这一方向的 web discovery screen 与两项
可读原始比较没有发现直接同构定理；这不是不存在性证明。详情见
`N3_PROFILE_CLASS_SECOND_ORDER_PRIMARY_PRIORITY_AUDIT_20260927.md` 和
`N3_PROFILE_POSTERIOR_FIRST_VARIATION_BL_PRIORITY_AUDIT_20260927.md`。

**提交所需外部信息（不能代填）：** 当前 `main.tex` 的 `\\author{}`、`\\date{}`
仍为空；正式稿需作者姓名、单位及通讯作者/邮箱（按用户提供内容写入）。
精确 2025 CAS 数学大类二区仍需从有权限机构/官方表取得期刊 ISSN 原表行；
若选 *Inverse Problems*，还需作者给出真实 inverse-problem application/motivation，
不能为迎合期刊范围虚构应用。

加权 posterior 的 `ε` 阶展开已在明确测试函数类上完成并写成论文定理；
证据见 `N3_PROFILE_WEIGHTED_PHYSICAL_FIRST_VARIATION_EVIDENCE_20260927.md`。
任意非线性 `F` 的 canonical selected-cell 版本仍未闭合；周期原图的
拟议 `D/sqrt(G₀)` 直接替换被 Lean 反例否定，正确的原 canonical 图行列式
`D/G₀` 已证明。原 least-grid COV 证书还直接给 sheet-centred **整格** 的
`D>0` 和逆 Jacobian `G₀/D`，无需安全窗半径。仍缺跨秩中心分类、
可数物理 `G_q` 收费与一般 NSR-S 装配。
原 least-grid sheet 球还已无条件覆盖一个基本周期区间上的统一厚度片层带；
把该 source union 的覆盖推广到全部非紧周期及处理孤立根支仍是 canonical
nonescape 的具体开放接口。

## 执行判据

这篇稿件的最低数学主张是**一个可复用的类定理 + 一个完全实例化的
非紧混合余维模型 + 真后验稀有分支修正**。只凭现有周期模型二项公式或
affine 校准，不标记“二区可投稿”。每个新增原子仍按
`TAO_WORKFLOW_ALIGNMENT_20260912.md` 先蓝图、后 Lean 核验、再独立来源比较
和台账晋级；缺失证明直接补，不以计划文字代替。

## 2026-10-08 AMC readiness reconciliation

**Status: manuscript substantially improved, not submission-ready and not fully closed.** The abstract is now below AMC's 250-word limit, six keywords remain within its 1–7 range, and a two-pass rebuild produced a 21-page PDF with no unresolved citations/references. The new direct numerical table matches the separately preregistered `2026-10-08-run-002` artifacts; the earlier run 001 remains explicitly inconclusive. Run 002 supports numerical corroboration only and its order-stability check is not a certified integration error bound.

**Still-open hard submission gates:** author names/order, affiliations/countries, and corresponding-author email; truthful data-availability and funding statements; each author's competing-interest declaration-tool output; and a generative-AI disclosure decision. AI-assisted manuscript prose revisions occurred in this workflow, so under the previously reviewed guide a disclosure is likely applicable; verify exact publisher wording. The exact authorized 2025 upgraded CAS Mathematics-major Zone 2 row for AMC (print ISSN 0096-3003) remains unverified. The publisher's current journal page displays IF 3.2, but this does not certify the CAS zone or resolve the precise JCR-year convention.

**Correct second-stage contribution inventory (do not conflate with QTDS):** The paper's central hard result is not the two examples or their quadrature. For every stated `PeriodicSimpleRootProfile`, it proves the full, untruncated standard-Gaussian evidence expansion `E_g(ε)=L_g ε+A_g ε²+o(ε²)` with explicit positive coefficients under one physical allocation. The proof obtains the moving noncompact sheet's `o(ε²)` remainder by odd first-variation cancellation and domination, sums the countable isolated-root family with a Gaussian majorant, and derives a profile-based exterior energy gap for the complement. The actual posterior on that same root-box union has rare-mass coefficient `A_g/L_g`, with fixed-root rates. Further stage-two results include the explicit whole-posterior sheet law; conditional atomic root law and discrete root-label `ℓ¹` convergence; explicit physical total-variation obstructions (distance one under the probability convention); weighted first posterior correction for a stated observable class; tangential signed correction and its TV boundary; exact ambient bounded-Lipschitz distance order `Θ(ε)`; a second non-sine transverse example; and a cubic-degeneracy obstruction to a uniform isolated-box `O(ε²)` estimate. These results are formalized and crosswalked in `todo/N3_SECOND_STAGE_PERIODIC_MANUSCRIPT_MATH_AUDIT_20260927.md`. The original canonical selected-cell theorem is a distinct sine-only conditional result under an unproved nonescape premise, not the source of the unconditional physical-allocation theorem.

The earlier QTDS-facing manuscript is a separate paper: shared residual-map/setup material is not being counted as a stage-two theorem; its dynamical orbit/crossover/entrance-time conclusions are not imported here. Conversely, the class-level second evidence coefficient and the stage-two physical posterior correction/rare-root assembly are substantive stage-two contributions and must be assessed on their own.

**Largest remaining scholarly/editorial risk:** novelty/transferability and journal fit—not an absence of substantive second-stage mathematics. The theorem-level prior-art screen is materially improved but bounded; no direct theorem covering the noncompact sheet plus countably many isolated roots with summable tails has been verified, and absence has not been proved. The unconditional result is strong at its explicit periodic simple-root class and physical-allocation scope; it is not a general theorem for arbitrary noncompact fibres. AMC's official scope emphasizes computational work, algorithms, analysis, and numerical results; the added table helps, but remains finite-range corroboration rather than a new computational method/application. That is a real fit risk, not a reason to understate or merge the mathematical contribution with QTDS.

**Remaining technical/submission work:** priority screen; final reference/style and source-package audit; decide persistent access to Lean and numerical artifacts; rerun relevant Lean/trusted-boundary checks at a recorded state (no fresh Lean build was run during the last manuscript rebuild); and recheck the live author guide/portal. A fresh fetch of the official AMC guide on 2026-10-08 was CAPTCHA-blocked, so the checklist uses the prior accessible official-guide review and flags portal revalidation.
