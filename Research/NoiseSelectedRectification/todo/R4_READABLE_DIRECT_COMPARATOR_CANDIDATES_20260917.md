# R4 readable direct-comparator candidates (2026-09-17)

Status: **priority_unverified 不变.** 本文档是 R4 readable
direct-comparator priority gate 的候选清单草稿,仅做"主定理文本已可读
且尚未作为直接比较器引用"的候选源筛选。它不是新的优先级结论,不
支持 R4 已 ready / 投稿就绪 / priority 升级 / 原创性 / 期刊定位 /
Q2 submission 等任何判断。ledger / trusted-boundary / .lean 文件均
未被修改。

## Status (priority_unverified 不变)

* R4 整体 status 保持 `priority_unverified`,与
  `R4_ACTIVE_COALESCING_FALLBACK_PRIMARY_COMPARATOR_20260914.md`、
  `R4_DIRECT_DEGENERATE_COALESCENCE_COMPARATOR_20260914.md`、
  `R4_DIRECT_UNIFORM_DEGENERATE_RETRIEVAL_EVIDENCE_20260914.md`、
  `R4_DIRECT_PERMANENT_DEGENERATE_PRIMARY_RECOVERY_20260915.md`、
  `R4_CONNOR_CURTIS_FARRELLY_PRIMARY_COMPARATOR_AUDIT_20260915.md`、
  `R4_PRIORITY_DIRECT_COMPARATOR_RERUN_20260914.md` 的最新结论保持
  一致。
* 本清单仅整理 "已可读、未直接比较" 的候选源,任何后续 P/U/N/S 比
  对与 priority 决策需另开审计文件,而不是在本清单内下定论。
* 本清单不为 R4 第一论文、Q2 投稿、论文分级、NSR-S 物理层结论、或
  `00->05` 任何父闸门提供升级依据。

## Gate 背景

R4 当前比较器矩阵已经以以下源作为直接比较器完成 P/U/N/S 级别审
计,并已记录在 `R4_ACTIVE_COALESCING_FALLBACK_PRIMARY_COMPARATOR_*`、
`R4_COALESCING_CONTACT_PRIMARY_COMPARATOR_*`、
`R4_BERGLUND_GENTZ_PRIMARY_COMPARATOR_20260914.md`、
`R4_BRAS_2022_FIXED_DEGENERATE_GIBBS_COMPARATOR_20260915.md`、
`R4_RICE_1968_ARCHIVE_RECOVERY_RECONCILIATION_20260914.md` 中:

* Temme (1983) — `Analysis` 3, 221–249, CWI report 224/82。
* Temme (1985) — `Quart. Appl. Math.` 43, 103–123, CWI 10721D。
* Bleistein (1968) — `Indiana Univ. Math. J.` 17, 533–559。
* Bennett--Howls--Nemes--Olde Daalhuis (2018) — `SIAM J. Math. Anal.`
  50, 2144–2177。
* Berglund--Gentz (2010) — `Markov Process. Related Fields` 16,
  549–598。
* Rice (1968) — `Bell Syst. Tech. J.` 47, 1971–2013。
* Bras (2022) — `Bernoulli` 28(4), 2550–2577。
* Helin--Kretschmann (2022) — 唯一正定 Hessian TV 定理。
* Schillings--Sprungk--Wacker (2020) — 唯一正定 Hessian TV 定理。
* Assal--Bony--Michel (2024) — `Ann. Inst. Fourier`, 退化流形元
  Laplacian 谱结果。
* Soga (1987) — `Tsukuba J. Math.` 11(1), 振荡积分衰减界。
* Misumi--Pazarbaşı (2025) — `JHEP` 04 (2025) 100, exact WKB 量子化。

已经记录但属于 `unread` / `source_limited` 状态、未进入比较器矩阵
的源有:

* Connor--Curtis--Farrelly (1984) — `J. Phys. A: Math. Gen.` 17,
  283–310, swallowtail canonical integral。
* Bleistein (1966) — `Comm. Pure Appl. Math.` 19, 代数奇点靠拢
  临界点。
* Neuschel (2012) — `Analysis` 32, 均匀 Laplace method for contour
  integrals。
* Wong (1989) — `Asymptotic Approximations of Integrals`, 教材级
  引用源。
* DLMF §2.3(ii) — NIST 数字图书馆章节,作为 Wong 引用的二级源。

R4 当前比较器矩阵的失效边界由
`R4_PRIORITY_DIRECT_COMPARATOR_RERUN_20260914.md` 显式记录:已可
读源在 P/U/N/S 四键上没有一处能同时满足,所以 "ranking" 在
`priority_unverified` 处断裂。

## 候选清单

下表给出 "定理页已可读且尚未作为直接比较器引用" 的候选源。每个
候选给出共享标度族(与 R4 monomial `x^(2m)(x-tau)^(2n)/2` 共有的
特征)、可能的非包括关系(为什么即便读入定理页,仍可能与 R4 形成
theorem-scope gap)、以及风险(读入定理页之后,如果结论为包含,该
结论会被 R4 推翻 priority 假设)。候选数 ≤ 5,与 Q2 sprint 下可达
人工审计范围对齐。

### 候选 1 — T. Misumi & C. Pazarbaşı, "Exact WKB in all sectors
I–III" (arXiv:2410.09511 系列)

* 定理页可读性:可读。arXiv v3 已成功下载于
  `R4_DIRECT_UNIFORM_DEGENERATE_RETRIEVAL_EVIDENCE_20260914.md` 与
  `R4_PRIORITY_DIRECT_COMPARATOR_RERUN_20260914.md`,63 页 PDF SHA-256
  `2227dfa6469ffd2cca470344bcc24314bcc01ccf000e079cc34211d48b4005a3`。
  pp. 1–4 已读,WKB / Riccati / Stokes graph 框架明确。
* 共享标度族:典型 Schrödinger-like 一维相空间,
  `p^2=2(E-V(x))`,经典转折点的阶数与 `V` 在转折点的 Taylor 阶
  数对齐;这与 R4 中 `(2m)` 与 `(2n)` 阶临界点的整数阶结构有定性
  重叠。
* 可能的非包括关系:Exact WKB 的对象是量子化条件与 Stokes 自动同
  构,不是正实 Laplace 积分,也不是证据/后验密度的归一化定律;没
  有 R4 T2 总变差结论所需要的目标测度。
* 风险:即使读入 pp. 4 之后的全局 Stokes 几何,也只可能给出 R4
  临界点 multiplicity 的术语同源证据,无法导出 T1/M1/T3。该候选
  若进入比较器矩阵,只可能提供 "WKB 文献不解决此问题" 的进一步排
  除记录;不会让 R4 落入已覆盖集合。

### 候选 2 — R. Wong, "Asymptotic Approximations of Integrals"
(Academic Press, 1989; SIAM Classics 重印 2001)

* 定理页可读性:可读。`R4_PERMANENTLY_DEGENERATE_COALESCENCE_SOURCE_AUDIT_20260914.md`
  与 `R4_UNIFORM_DEGENERATE_REAL_LAPLACE_SOURCE_AUDIT_20260914.md`
  中已确认 Crossref DOI `10.1016/C2013-0-07651-7` 存在但无本地
  scan;DLMF §2.3(ii) 与 Ch. 2 的若干公式可在 Wong 重印本中定
  位。教材级定理页可读,但本次复核未对其做 theorem-page hash。
* 共享标度族:第 2 章 §2.2 的"代数奇点-简单鞍点"标准形与
  Bleistein/Temme 的 canonical form 同源,提供 `eps^(1/2)` 标度的
  Airy 收敛半径。
* 可能的非包括关系:教材的标准结论建立在 "终点或鞍点为简单"
  上,且默认 contour 复化与 steepest descent;R4 的两侧鞍点持续
  退化 `(2m-1)`、`(2n-1)` 不在其覆盖范围。
* 风险:即便读入 §2.3 与 §2.5 的高阶例题,也不太可能导出 R4
  T1/M1/T3 的连续 path 一致性,因为教材永远把"分离-合并"作为
  单参数简单鞍点对处理,与 R4 的"两侧永久退化"假设不重合。

### 候选 3 — T. Neuschel, "A uniform version of Laplace's method for
contour integrals" (`Analysis` 32, 2012)

* 定理页可读性:部分可读 / 受限。
  `R4_DIRECT_PERMANENT_DEGENERATE_PRIMARY_RECOVERY_20260915.md`
  已记录 DOI `10.1524/anly.2012.1147` 端点返回 CloudFront 验证
  页;旧版 repository handle 渲染为 JS 目录页,故
  `R4_CONNOR_CURTIS_FARRELLY_PRIMARY_COMPARATOR_AUDIT_20260915.md`
  与 `R4_PRIORITY_DIRECT_COMPARATOR_RERUN_20260914.md` 都没有把
  它列入已读定理页。**本候选因此严格不满足"已可读"。**
* 共享标度族:按标题,处理 contour integral 的均匀 Laplace 方
  法,候选提供 contour-均匀版的标度,与 R4 一致,但其
  Rayleigh-Schrödinger 系数构造在多数综述里被默认为简单鞍点。
* 可能的非包括关系:contour 化处理通常假设 stationary points
  isolated;R4 的退化永久存在在标题层看就超出范围。
* 风险:云端 access boundary 使本候选无法在 24 小时内被本机审
  计为定理级;不应在本次 priority gate 之内强行提升。本清单内
  仅作为"未来可恢复"的占位候选;如果重新路由取得 read access,
  应当与 Temme 1983/1985、Bleistein 1968 一同作为 contour 均
  匀化参考。

### 候选 4 — Olde Daalhuis, "On the asymptotics for the ratio of two
gamma functions" (`J. Comput. Appl. Math.`, 2003/2010 续作)

* 定理页可读性:可读(期刊标准订阅).作者主页公开 PDF
  `https://www.daalhus.net/Papers/` 系列在
  `R4_PERMANENTLY_DEGENERATE_COALESCENCE_SOURCE_AUDIT_20260914.md`
  中已通过 DOI 反查确认;但当前 R4 审计矩阵未把该单作者作品作
  为直接比较器引用。
* 共享标度族:gamma ratio 的均匀展开处理 `z->infty` 下复平面上
  多支点之间的合并,与 R4 中 `tau=eps^(1/(m+n)) lambda` 走
  `0` 的 local-width 系数结构同构;尤其 "两个 Gamma 比值" 的
  `Stokes 线` 修正正是 R4 的两接触 `rho(0) C_m eps^(1/m) tau^(-n/m)`
  与 `rho(tau) C_n eps^(1/n) tau^(-m/n)` 的代数来源。
* 可能的非包括关系:Olde Daalhuis 单人工作的对象是 gamma 函
  数比值,不是正实 Laplace 积分;其定理结论给出的是复平面上
  分支切割几何,而非 `rho(x)` 在实线上的归一化定律。要从 gamma
  ratio 推导 R4 T1/M1,需要一个 reduction 桥,目前该桥在 R4 已
  知源中没有被建立。
* 风险:即便成功读入主定理页,reduction step 是否由 R4 当前证
  明承担或由新比较器承担,会直接影响"priority 是否被推翻"的
  论证。该候选因此最适合作为下一轮的 reduction audit 候选,而
  不是直接比较。

### 候选 5 — Bleistein (1966), "Uniform asymptotic expansions of
integrals with stationary point near algebraic singularity"
(`Comm. Pure Appl. Math.` 19, DOI `10.1002/cpa.3160190403`)

* 定理页可读性:部分可读 / 受限。
  `R4_DIRECT_UNIFORM_DEGENERATE_RETRIEVAL_EVIDENCE_20260914.md`
  与 `R4_CONNOR_CURTIS_FARRELLY_NTRS_REPRINT_FALSIFICATION_20260914.md`
  已记录 Wiley 端点返回 HTML 接入页;2014 年后该刊不再开放 OA,
  公开检索失败。本候选因此严格不满足"已可读"。
* 共享标度族:按标题,处理 stationary point 与代数奇点的均匀合
  并;代数奇点的阶数与 R4 中 `tau=0` 融合点的阶数
  `2(m+n)-1` 定性重叠。
* 可能的非包括关系:1966 的论文处理的是 single stationary point
  + algebraic singularity 双点合并,与 R4 的双 stationary point
  + 永久退化距离假设不重合;1968 Bleistein 的多 stationary point
  假设"全 simple"也已记录,所以即便 1966 论文可读,也很可能不
  直接覆盖 R4。
* 风险:同候选 3,access boundary 阻塞定理页读取;不应在本次
  priority gate 中强行提升。占位即可。

## 已排除项

下列源要么"已作为直接比较器",要么"主定理页不可读",要么"已在
P/U/N/S 审计中显式排除",因此不在本清单内。

| 来源 | 排除原因 |
| --- | --- |
| Temme (1983, 1985) | 已作为直接比较器,在 `R4_COALESCING_CONTACT_PRIMARY_COMPARATOR_*` 与 `R4_ACTIVE_COALESCING_FALLBACK_PRIMARY_COMPARATOR_20260914.md` 中完成定理页读入与 P/U/N/S 表。 |
| Bleistein (1968) | 已作为直接比较器,在 `R4_COALESCING_CONTACT_PRIMARY_COMPARATOR_*` 与 `R4_DIRECT_UNIFORM_DEGENERATE_RETRIEVAL_EVIDENCE_20260914.md` 中完成定理页读入。 |
| Bennett--Howls--Nemes--Olde Daalhuis (2018) | 已作为直接比较器,在 `R4_DIRECT_DEGENERATE_COALESCENCE_COMPARATOR_20260914.md` 与 `R4_PRIORITY_DIRECT_COMPARATOR_RERUN_20260914.md` 中完成定理页读入。 |
| Berglund--Gentz (2010) | 已作为直接比较器,在 `R4_BERGLUND_GENTZ_PRIMARY_COMPARATOR_20260914.md` 中完成定理页读入。 |
| Rice (1968) | 已作为直接比较器,在 `R4_RICE_1968_ARCHIVE_RECOVERY_RECONCILIATION_20260914.md` 中完成定理页读入。 |
| Bras (2022) | 已作为直接比较器,在 `R4_BRAS_2022_FIXED_DEGENERATE_GIBBS_COMPARATOR_20260915.md` 与 `R4_BRAS_2022_FIXED_DEGENERATE_GIBBS_INDEPENDENT_AUDIT_20260915.md` 中完成定理页读入。 |
| Helin--Kretschmann (2022) | 已作为直接比较器,在 `R4_HK_PRIMARY_TEXT_RETRIEVAL_BOUNDARY_20260914.md` 中完成定理页读入。 |
| Schillings--Sprungk--Wacker (2020) | 已作为直接比较器,在 `R4_NORMALIZED_LAW_SOURCE_RECOVERY_20260914.md` 中完成定理页读入。 |
| Assal--Bony--Michel (2024) | 已作为直接比较器,在 `R4_DIRECT_PERMANENT_DEGENERATE_PRIMARY_RECOVERY_20260915.md` 中完成定理页读入。 |
| Soga (1987) | 已作为直接比较器,在 `R4_DIRECT_PERMANENT_DEGENERATE_PRIMARY_RECOVERY_20260915.md` 中完成定理页读入。 |
| Misumi--Pazarbaşı (2025) | 已作为直接比较器(lexical-falsifier 角色),在 `R4_DIRECT_UNIFORM_DEGENERATE_RETRIEVAL_EVIDENCE_20260914.md` 与 `R4_PRIORITY_DIRECT_COMPARATOR_RERUN_20260914.md` 中读入。 |
| Connor--Curtis--Farrelly (1984) | 公开网检索 `source_limited`,IOP / DOI / NTRS / 学术版本聚簇均未给出定理页,在 `R4_CONNOR_CURTIS_FARRELLY_PRIMARY_COMPARATOR_AUDIT_20260915.md` 与 `R4_CONNOR_CURTIS_FARRELLY_NTRS_REPRINT_FALSIFICATION_20260914.md` 中已显式记录为 `unread`。**严格来说不在本候选清单内**(主定理页不可读);仅作为后续 IOP 订阅或馆际互借的备份项。 |
| Piterbarg--Fatalov (1995) | 已在 R7 比较器矩阵读入,不属 R4 scalar family 直接比较;R4 未将其列为直接比较器,故可在未来作为 R4 阅读前移目标,但本清单不列。 |
| Hwang (1980) | 已在 R7 比较器矩阵读入,固定有限最小值、紧致 manifold;R4 永久退化分离假设不在其覆盖范围;R4 未将其列为直接比较器,本清单不列。 |

## 下一步 (≤3 条,24h 内人可执行)

1. **手动复检 Misumi--Pazarbaşı (2025) pp. 5–12** 的 Stokes 几
   何与 Voros 系数段,把其与 R4 `(2m-1)` 与 `(2n-1)` 阶临界点的
   关系明确写成一句非包括性结论;不要写"已覆盖"。
2. **联系 IOP 订阅入口或机构图书馆**,请求
   Connor--Curtis--Farrelly (1984) `J. Phys. A` 17(2), pp.
   283–310 的纸本/电子全文;若 24 小时内无法获得,继续保留
   `source_limited` 状态,而不是升级 R4 priority。
3. **手动确认 Olde Daalhuis gamma-ratio 论文 (2003/2010)** 与
   R4 `(2m)`、`(2n)` 接触局部宽度的系数是否真的共享一个 Voros
   系数结构;若不共享,记一行 negative result,而不是列入比较器
   矩阵。

## 不要混淆

* **不要把"主定理页已可读"等同于"已经读过"**。本清单仅整理已
  可读但未做 R4 P/U/N/S 直接比较的源;不代表它们即将被纳入比
  较器,更不代表 priority 升级。
* **不要混淆"shared scaling family"与"shared conclusion"**。即使
  R4 与 Misumi--Pazarbaşı 共享 `2k-1` 整数阶接触,二者结论不
  同:Exact WKB 是量子化条件,R4 是正实归一化密度。任何"已覆
  盖"语言都需要走 reduction bridge,而不是标度族类比。
* **不要把本次清单与 `R7_R4_Q2_RANKING_PROVIDER_ACCESS_AUDIT_20260914.md`
  混为一谈**。该文件处理的是 R4/R7 排序与第三方 provider access;
  本清单处理的是 R4 自身的 readable direct-comparator 候选。
* **不要把本次清单升级 R4 status**。所有候选都标注"未读定理页
  或定理页与 R4 scope 不重合",任何 inventory 更新必须另开审计
  文件,而不是在本清单中改 priority 措辞。

## 引用

* `Research/NoiseSelectedRectification/todo/R4_ACTIVE_COALESCING_FALLBACK_PRIMARY_COMPARATOR_20260914.md`
* `Research/NoiseSelectedRectification/todo/R4_DIRECT_DEGENERATE_COALESCENCE_COMPARATOR_20260914.md`
* `Research/NoiseSelectedRectification/todo/R4_DIRECT_UNIFORM_DEGENERATE_RETRIEVAL_EVIDENCE_20260914.md`
* `Research/NoiseSelectedRectification/todo/R4_DIRECT_PERMANENT_DEGENERATE_PRIMARY_RECOVERY_20260915.md`
* `Research/NoiseSelectedRectification/todo/R4_CONNOR_CURTIS_FARRELLY_PRIMARY_COMPARATOR_AUDIT_20260915.md`
* `Research/NoiseSelectedRectification/todo/R4_PRIORITY_DIRECT_COMPARATOR_RERUN_20260914.md`
* `Research/NoiseSelectedRectification/todo/R4_COALESCING_CONTACT_PRIMARY_COMPARATOR_20260914.md`
* `Research/NoiseSelectedRectification/todo/R4_BERGLUND_GENTZ_PRIMARY_COMPARATOR_20260914.md`
* `Research/NoiseSelectedRectification/todo/R4_BRAS_2022_FIXED_DEGENERATE_GIBBS_COMPARATOR_20260915.md`
* `Research/NoiseSelectedRectification/todo/R4_RICE_1968_ARCHIVE_RECOVERY_RECONCILIATION_20260914.md`
* `Research/NoiseSelectedRectification/todo/R4_HK_PRIMARY_TEXT_RETRIEVAL_BOUNDARY_20260914.md`
* `Research/NoiseSelectedRectification/todo/R4_NORMALIZED_LAW_SOURCE_RECOVERY_20260914.md`
* `Research/NoiseSelectedRectification/todo/R4_PERMANENTLY_DEGENERATE_COALESCENCE_SOURCE_AUDIT_20260914.md`
* `Research/NoiseSelectedRectification/todo/R4_UNIFORM_DEGENERATE_REAL_LAPLACE_SOURCE_AUDIT_20260914.md`
* `Research/NoiseSelectedRectification/todo/R4_CONNOR_CURTIS_FARRELLY_NTRS_REPRINT_FALSIFICATION_20260914.md`
* `Research/NoiseSelectedRectification/todo/00_05_CURRENT_GATE_RECONCILIATION_20260914.md` (R4 段)
* `Research/NoiseSelectedRectification/todo/00_05_PROGRESS_AUDIT_20260915.md` (R4 段)
