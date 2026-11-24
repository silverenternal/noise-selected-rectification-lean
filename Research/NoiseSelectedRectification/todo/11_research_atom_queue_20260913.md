# 可独立推进的数学研究原子队列

用户于2026-09-13要求完善TODO、并行探索潜在可发表理论，允许先证明原子再桥接。本队列扩展研究工作，不替代00→05门序，也不预授予创新性。每项先写精确blueprint，完成Lean/kernel+axiom检查后才标passed；经典工具的形式化与数学首次性分别记录。

2026-09-14 fast-submission override: through Sep 21, a new queue item may be
active only if it meets the artifact-admission rule in
`07_q2_fast_submission_execution_constraint_20260914.md` and names its paper
route predecessor. Otherwise classify it `deferred`; a locally passed atom
never supplies a novelty or submission status by itself.

2026-09-14 hard route constraint: the one-week target is the fastest
defensible Q2-targeted mathematics-paper package with substantial originality
and firstness supported by primary theorem text. Retain only same-day
reviewable artifacts that advance R7 or its R4 fallback: proof-DAG nodes,
complete proof atoms, theorem-page comparisons, independent audits, or
manuscript/submission components. General NSR-S expansion and standalone Lean
wrappers are deferred unless recorded as a direct paper predecessor. On Sep
21 the ledger may say `submission_ready` only after complete proof,
independent audit, theorem-level primary-source non-subsumption analysis,
manuscript, and reproducibility/journal-fit materials; otherwise it must say
`narrowed` or `retired`.

2026-09-14 fastest-submission standard amendment:
`08_q2_fastest_submission_standard_amendment_20260914.md` controls task
selection for the rest of the sprint. Every active atom must create a
same-day theorem/proof, primary-source, audit, or manuscript artifact for R7
or R4; route decisions follow the earliest unresolved proof or source gate.

2026-09-14 high-originality delivery requirement:
`10_q2_high_originality_one_week_requirement_20260914.md` sets the required
paper threshold through Sep 21. A queue item remains active only when it
removes a named proof, source-comparison, audit, manuscript, reproducibility,
or verified-Q2-journal-fit gate for a theorem capable of meeting that
threshold. It does not license a novelty or firstness label before the final
primary-source audit.

2026-09-14 controlling fastest-Q2 amendment:
`12_q2_fastest_submission_operating_amendment_20260914.md` controls resource
allocation where the preceding sprint notes differ. The required one-week
output is a reviewable package for the fastest defensible Q2 mathematics
submission. Each admitted atom must identify its R7/R4 predecessor, manuscript
location, falsification source, same-day artifact, owner, and decision date;
otherwise it is `deferred`.

2026-09-14 latest one-week submission directive:
`13_q2_one_week_high_originality_submission_directive_20260914.md` is the
latest controlling allocation rule. It retains only R7/R4 predecessors that
can deliver a same-day proof, readable primary-source comparison, independent
audit, manuscript, reproducibility, or journal-fit artifact. Its Sep 21
deadline does not relax the required complete proof, theorem-level
non-subsumption analysis, or claim-language gate.

| ID | 原子目标 | 可发表潜力与失败边界 | 当前状态 | owner |
|---|---|---|---|---|
| R1 | 从实际F-derived evidence下界推出epsilon sqrt(log(1/epsilon))尺度的真实posterior残差收缩率及多项式尾率 | 一般nonproper设置下的定量工具；需检验是否可改善为epsilon尺度并寻找sharpness，不能将residual concentration称tightness，也不能将Chernoff代数称首创 | passed（收缩率原子；sharpness另开） | g2_owner_multiplicity |
| R2 | 次水平集prior质量的power law与Gaussian evidence的阶数关系；先必要估计，再局部充分性 | 给出可检验的几何/测度判据，可能用于区分G_q与最小需要条件；Tauberian/Laplace机制经典，潜在创新须在最弱条件、nonproper反例或新的等价性中落实 | in_progress | g3_observable_limit |
| R3 | 实际zero slice的加权Hausdorff面积转移，再组合共同半径的intrinsic rectangle coefficient | 主线关键缺口，可能完成一般局部理论，但局部area公式本身不是新数学原理 | in_progress | n6_r32 + root |
| R4 | 固定 Gaussian 先验下高阶单项式接触的精确证据尺度 | 已完成单点 `u^k` 的 `epsilon^(1/k)` 精确渐近，并对显式 `x^2(x-1)^4` 模型证明实际 Gaussian 四阶 cutoff evidence/total evidence -> 1；结论依赖固定 cutoff，未给一般多接触分类、cutoff 精确系数或 NSR-S 推广。经典 Laplace 尺度不作为首次性主张 | passed（显式双接触选择原子） | high_order_selection + two_contact_selection |
| R5 | clean Gaussian-compatible nonproper 边界模型 | 已证明 P1 标量 Gaussian 模型中光滑正则零点、非可和分支预算与真实后验非紧性可同时发生；尚未声称该例已编码为 NSR-S skeleton | passed | clean_nonproper_boundary |
| R6 | 两个永久高阶接触合并时的统一小噪声过渡、归一化 law 与分离端匹配 | 标量 T1/T2/M1/T3 已有完整常规证明，临界缩放代数已通过受信 Lean 审计；统一合并渐近是经典方法，永久退化的直接比较文献和归一化 law 文献尚未完成定理页排除，不能称首创或投稿就绪 | in_progress (`priority_unverified`) | coalescing_contact_sprint |
| R7 | 非紧正则零纤维的 Gaussian 逃逸相变与归一化边缘 law | 字面模型三相 evidence/TV law、有限双侧尾的临界/超临界 TV 原子、精确对数尾族 `q=alpha log(1+x^2)` 的证据/边缘 TV，以及缩放法向联合 TV law和有界正系数稳定性，均已在精确标量范围内经独立审计。bounded-Borel 系数交替块反例已独立审计：在 `eta<=1` 逃逸相中，仅删除正侧尾极限可使符号边缘出现 `1/2` 与 `1/3` 两个子序列极限；该锐利边界已并入主稿。Maslov--Fedoryuk、Chebotarev、May 2000 Watanabe 作者稿、已恢复的 Watanabe 2001 Theorems 1--2 与单模归一化 Laplace 比较均不直接覆盖 R7；进一步 minimum-at-infinity 或非紧比较仍未完成，不能称一般非紧定理或首创 | in_progress (`analytic_complete`, `priority_unverified`; oscillation boundary `passed`) | beta_phase_sprint |
| R7-SR | 双侧有界 Borel 系数的逃逸符号比值判据 | 对 `eta<=1`，两支倒数累积量之比收敛当且仅当符号边缘收敛；交替块例子显示两支各自的倒数 Cesaro 均值可不收敛而符号仍收敛。常规证明和独立审计已完成；交替 `b` 已在全半轴定义，故 `A_-=A_+/2` 与 `R=2/3` 对每个正累计质量成立。可读一手比较和主稿整合仍未完成，不能称新颖或投稿就绪 | in_progress (`proof_complete`, `audit_passed`, `source_comparison_pending`, `priority_unverified`) | root |

2026-09-24 queue update: the R4 compact positive-separation subtask now has
a passed pointwise producer,
`R4CompactPointwiseDomination20260924.lean`.  It provides three unassembled
centre/tail comparisons only.  The next admissible R4 consumer must first
state a measurable region split and an integrable common majorant; no
normalizer or ratio conclusion is queued from this atom alone.

## 共同研究要求

- 证明对象必须是actual residual、actual prior/posterior或清晰独立的数学命题；不得将目标budget、limit或Jacobian作为包装假设。
- 可拆必要方向、充分方向、sharpness、稳定性为不同原子，不为易编译而偷换完整目标。
- 对R1/R2先从已证前驱推导，补缺失估计；文献对照与反例检验可以在原子实现后并行推进，但发表/首次性结论需要独立source gate。
- 任何新反例若否定当前NSR-S假设足以推出目标，必须回写retirement/修正条件，而不是隐藏例外。
- agent负责独立文件，root统一集成、状态、coverage；编译期间继续可独立的证明。

## 与主TODO关系

R1服务N3/G2-3定量后验性质；R2服务N1/N2和G1-2的几何budget比较；R3服务N1/G2-1内禀系数。G3/PDE与G4/OU一般结论仍不能由这些原子直接升级。新研究原子开始不意味着原JMAA工作已升到某个期刊档次。

R1已交付 `P2NSRSResidualContractionRate.lean`，blueprint/evidence见 `G2_NSRS_RESIDUAL_CONTRACTION_RATE_*_20260913.*`。R1-S 已在弱固定先验类通过：固定连续加 Dirac 概率先验、固定恒等 residual 与导出的线性 evidence floor 可使实际后验沿序列集中在 `epsilon sqrt(log(1/epsilon))` 阶，见 `R1_FIXED_PRIOR_SHARPNESS_PUBLICATION_AUDIT_20260914.md`。该紧支撑原子先验不满足 `GaussianPriorCompatibility`，所以 NSR-S Gaussian-prior sharpness 仍未解决，不预称 log 最优或发表创新。

R6 的已证分析范围见
`R4_COALESCING_CONTACT_ANALYTIC_EVIDENCE_20260914.md`、
`R4_COALESCING_CONTACT_T3_EVIDENCE_20260914.md` 与
`R4_COALESCING_CONTACT_LEAN_ATOMS_20260914.md`；投稿门槛和优先权边界分别
见 `R4_COALESCING_CONTACT_SUBMISSION_READINESS_20260914.md` 与
`R4_COALESCING_CONTACT_PRIMARY_PRIORITY_AUDIT_20260914.md`。R7 的相变与
归一化 law 证据见 `R2_NONCOMPACT_BETA_PHASE_EVIDENCE_20260914.md` 和
`R2_NONCOMPACT_BETA_PHASE_SCALED_LAW_EVIDENCE_20260914.md`，一手文献门槛
见 `R2_NONCOMPACT_BETA_PHASE_PRIMARY_AUDIT_20260914.md`；有限尾与对数尾
推广分别见 `R2_NONCOMPACT_PHASE_ROBUST_EXTENSION_20260914.md` 和
`R2_BETA_LOG_TAIL_CRITICAL_PHASE_20260914.md`。
