# Lean 补充材料图注与日志访问方案草案

**2026-11-25 更新：** Lean 附件不是 QTDS 强制项，也不再设置额外负责人的单独签核门槛。是否纳入应依最终稿内容和实际可准备的文件决定；如果纳入，由执行者核对其精确内容、覆盖及期刊格式，并与作者批准的最终稿保持一致。下文历史的独立负责人签核要求不再适用；不得把这些历史要求当作期刊规定。

2026-11-24；**仅供负责人及作者核对，尚未获批准，不可作为投稿放行记录。**
负责人为用户。稿件、作者顺序、通讯作者、单位、默认邮箱和最终资源编号均需作者核定；
邮箱暂沿用现有候选附件所载默认值，用户稍后提供或确认。

## 待核对的实际文件及证据

- 候选 Online Resource 1：`QTDS_Online_Resource_1_Lean_Source_Candidate.zip`，
  SHA-256 `ee2b47cde0587a6319fffcae3b510f1aedbe3e81f7d0b9d92ffc3b6bb927278d`。
  本草案不修改这一冻结文件。其根目录 README 显示题目、期刊、作者、单位和邮箱，但这只是待核实的既有元数据。
- 单独的 **内部审阅用** 日志包：`QTDS_LEAN_REPLAY_EVIDENCE_REVIEW_20261124.zip`，
  SHA-256 `cada1f66a938000deb9220fcb14813c2f508f367133bb38f967202fb37523cd7`。
  这不是可直接上传的最终 Online Resource：其 README 尚未包括所有确认后的期刊、作者及通讯元数据，且明确标记为 review。
- 冻结源附件的 README 引用 `verification/lean_build_replay_20261025.log` 和
  `verification/trusted_boundary_replay_20261025.log`；这两份文件**不在源 ZIP 内**。
  没有第二份证据或持久位置时，下载者无法按源 README 中的相对路径读取日志。四份现有日志及逐项 SHA-256 见
  [复现与交接记录](../QTDS/QT_SUPPLEMENT_HANDOFF_20261124.md)。
- 精确源候选在 2026-11-24 解压后以已核对九个固定版本的本地依赖缓存重建：`lake build` 完成 8,750 jobs；
  `lake env lean scripts/QTDSCompanionTrustedBoundary.lean` 报告 2,369 个受检 `VPSP` declarations。
  此结果只涉及附件所列范围；不证明全篇已经 Lean 形式化，也不代替附件负责人及作者批准。

## 可审阅的主稿图注与说明（英文草稿）

保留已准确对应冻结附件的基本范围，以下文字需以最终选定附件和作者审定后的表述替换现稿相应段落；若选择方案 A，另需按下文增加 Online Resource 2 的正文引用和图注。

> **Online Resource 1.** Lean 4 source companion checking selected exact fibre and residual identities, profile-cell geometry, Gaussian root-packing bounds, and posterior-law interfaces. The companion includes selected dominated-convergence, whole-space evidence and posterior convergence against each fixed bounded Lipschitz test, in the archive’s stated conventions; it does not claim a verbatim formalization of all analytic derivations, displayed constants or one-dimensional coefficient formulas in this article. The basin, scalar capture, parabolic path, crossover, entrance-time, branch-criterion, and parameter-window results are outside its stated coverage. Consult the archive README, module map, and coverage notes for exact statements and differences in conventions.

上述图注不声称补充附件中含现有缺失的日志，也不把后续条件根盒候选当成已被附件覆盖。附件内有些常数、管域约定和高斯归一化约定与主稿显示形式不同，最终图注与 Code Availability 均须保留必要限制。源附件 README 现有图注比上文简短，最终仍须逐项核对两处措辞是否准确相容。

## 方案 A：单独准备日志作为 Online Resource 2

**可执行草案，尚未获得负责人、作者或期刊门户确认：** 保留源候选作为 Online Resource 1，另从六份已核对的日志制作新的、明确标识 Online Resource 2 的最终证据 ZIP。该新包需要一份新 README，含最终核定的文章标题、目标期刊、完整作者、通讯作者单位和真实邮箱，以及：所伴随的 Online Resource 1 的文件名和 SHA-256、六份日志各自可核实的日期/命令/哈希、历史归属歧义和各次重放的区别、覆盖限制和下面的解压说明。不能把当前内部审阅 ZIP 改名后直接当作已批准文件；新 ZIP 的 SHA-256 须在准备后重新计算。

正文中仅在两件资源都获得批准且门户接受这种安排时，加入：

> The source companion is provided in Online Resource 1. Its associated replay logs, including the historical files named in the source archive README and coverage note, are supplied separately in Online Resource 2. To reconstruct the paths mentioned in those source notes, extract Online Resource 1 and then copy only the `verification/` directory from Online Resource 2 into the same directory.

拟用第二份图注：

> **Online Resource 2.** Build and scoped trusted-boundary replay logs associated with the Lean source companion in Online Resource 1, including the 2026-10-25 records named in its README and the 2026-11-24 repeat. The logs document the stated commands and checked scope; they do not formalize the full article.

最终新包的操作说明必须根据它的实际文件名更新。审阅阶段针对**现有两个候选文件**已验证的示例是：

```sh
review_dir=$(mktemp -d)
unzip -q QTDS_Online_Resource_1_Lean_Source_Candidate.zip -d "$review_dir"
unzip -q QTDS_LEAN_REPLAY_EVIDENCE_REVIEW_20261124.zip 'verification/*' -d "$review_dir"
```

不能无条件整体解压两份现有 ZIP 到同一目录：它们各有不同的根 `README.md`，可能覆盖源附件说明。
如果最终 Online Resource 2 的目录结构改变，应重新测试以上命令和 README 一致性；上传前确认门户实际槽位、最终命名、资源编号和图注。

## 方案 B：在经批准的持久公开位置提供日志

**可执行草案，尚无已批准公开位置：** 保留源候选作为 Online Resource 1，由负责人选择可长期访问的公开归档位置，上传六份核对后的日志及明确的元数据/关联说明，记录持久 URL、版本、每文件 SHA-256 和访问日期。当前 GitHub 仓库为私有，不能作为公众已可访问的地址。实际上传或公开均未发生。

只有 URL 和访问方式真实建立、验证并获准后，正文/Code Availability 才可使用下列句式，且须替换方括号：

> The replay logs associated with the source companion in Online Resource 1 are available at [author-approved persistent URL]. The historical logs named in the source README can be placed under the extracted source archive's `verification/` directory as described at that location. The source archive SHA-256 and the individual log hashes are recorded there.

公开位置的说明需明确如何获得并逐个校验源 README 所列两份历史日志；如同时提供 2026-11-24 重放日志，须区分两次运行。实际 URL、访问权限和文件路径尚未知，故以上句式不可直接投稿。源 ZIP 本身不会因外部位置建立而自动获得这些文件，读者仍需按说明恢复目录结构。

## 两种方案均须先关闭的事项

1. 由用户选定方案，确认 Lean 附件是否作为 Online Resource 1、确切源 ZIP 哈希及范围；核对论文标题、作者、单位、通讯作者及最终邮箱。若元数据需改动源 ZIP，须重新计算哈希、检查修改范围、重建受影响证据并重新签核；不得沿用旧身份。
2. 核对作者对新增判据、参数窗和捕获层等结果的范围表述；现有附件不覆盖这些新内容。代码与数据可用性声明、正文引用、图注及投稿信应与实际选定方案一致。
3. 核实登录后的门户是否接受所选附件数量、文件类型及名称；逐个核对最终文件的文章及通讯元数据，并从实际拟上传文件检查读取、哈希和说明。根据 [QTDS 官方投稿指南](https://link.springer.com/journal/12346/submission-guidelines)，每份补充文件需含指定文章与通讯信息、在正文编号引用并有简明图注，且按收到版本发布。公开指南不证明本账户的实际门户槽位。
4. 取得用户对确切文件、范围及日志访问方式的签核，和全体作者对最终稿、声明与投稿的批准。没有这些记录时，继续标为待完成；不得对外发布或提交。

## 补充核查：覆盖说明还引用两条路径

冻结源 ZIP 的覆盖说明对解析积分覆盖的笼统排除与此次源码核查并不完全吻合，需由附件负责人核对并同步最终说明。冻结源 ZIP 的 `COVERAGE_AND_LIMITS.md` 还引用 `verification/lean_build.log`（其文字描述为 2026-10-23 构建）及 `verification/trusted_boundary.log`（其文字描述为 2026-10-25 scoped 检查）。先前四日志审阅 ZIP **不含这两个文件**，因此方案 A 或 B 必须也为这两条路径提供原始文件，并逐项核实日期与内容，不能用后续重放日志冒充历史构建。详见 [补充材料交接记录](../QTDS/QT_SUPPLEMENT_HANDOFF_20261124.md)。两条路径均存在于本机项目的 `verification/` 目录；关于最终访问位置及元数据，仍待负责人选择和作者签核。

特别是通用 `trusted_boundary.log` 的本机修改时间为 2026-10-23，而冻结覆盖说明将该路径关联至 2026-10-25；三个 checker 文件字节相同且正文无时间戳，修改时间本身可变，现有证据不能确定通用文件属于哪次运行。应保留为待核查的历史归属差异。

现已备好包含六份日志的 **未签核审阅候选** `../../outputs/QTDS_Submission_Package/QTDS_ONLINE_RESOURCE_2_LOGS_REVIEW_CANDIDATE_20261124.zip`，SHA-256 `6e434b541504fcbc179adef68c9947a7ede2a110b6ef53af00c52d139eac91a2`；其仅供比较，不代表已选择方案或获准上传。组合解压与六份原件字节比较见 [候选交接记录](../QTDS/QT_RESOURCE2_LOG_CANDIDATE_REVIEW_20261124.md)。

补充量词核查：附件所称 `BoundedLipschitzConverges` 逐个固定测试函数给出积分收敛，不能仅凭该定义声称附件证明了测试类上确界形式的 BL 距离收敛。主稿的数学结论与 Lean 附件覆盖是不同问题；最终说明须由负责人核实。

## 方案 C：单个修订源码与日志包（未选用）

已备独立的 [修订 Lean 审阅候选](../../outputs/QTDS_Submission_Package/QTDS_LEAN_REVISED_COVERAGE_LOGS_REVIEW_NOT_FOR_UPLOAD_20261124.zip)，SHA-256 `d769f2b40065c0631e2618c9e6874ca0498a3081484fe865d32c150316b8f717`；它保留原冻结包不变、仅修订三份说明并加入六份原始日志，原有 95 个项目 Lean 源及其他原文件逐字节一致。精确新包已 fresh-source、使用九项核对过的本地固定依赖缓存重建并通过 scoped checker，见 [重放记录](../QTDS/QT_LEAN_REVISED_CANDIDATE_REPLAY_20261125.md)。该文件明确标记仅供审阅，邮箱和元数据未签核；用户须决定是否采用、核查历史日志归属并批准确切最终包。选用或更改元数据后需重新计算哈希并复核受影响证据，不能直接上传当前候选。

### 方案 C 的最终化步骤（仅供选择后执行）

从材料自包含性看，可优先供负责人评估方案 C：它把现有六份历史日志与修订后的覆盖说明放在一个候选包中，减少单独恢复路径的工作；这不是对方案、公开或投稿的批准。若负责人选用 C，仍须按以下顺序完成：

1. 核实最终作者、通讯信息和邮箱，更新包内元数据及三份说明中的内部审阅标识；按实际决定的稿件范围核对论文的附件图注与 Code Availability。不要把未被附件覆盖的数学结论写成已形式化。
2. 将历史通用 checker 日志的日期归属保留为不确定；对有记录的 2026-10-25 重放引用带日期的日志。核查六份日志和说明的实际路径及哈希。
3. 形成确切的拟投 ZIP 后记录其 SHA-256，在干净解压目录重跑适用构建和 scoped checker，并记录依赖获取方式及结果。现有成功重放使用经版本核对的本机依赖缓存，不能称为所有依赖均从网络全新下载。
4. 2026-11-25 对当前候选的重放日志在候选 ZIP **外部**，是否提供、通过何种获批方式访问须决定。对最终 ZIP 的精确重放结果同样应以包外记录关联该 ZIP 哈希；若之后把日志加入 ZIP，包的哈希即改变，不能把此前重放称为对新包的精确重放。
5. 对确切最终文件、覆盖和日志访问方式取得用户签核，并取得作者及实际门户所需确认；不能直接上传当前带审阅标记的候选。
