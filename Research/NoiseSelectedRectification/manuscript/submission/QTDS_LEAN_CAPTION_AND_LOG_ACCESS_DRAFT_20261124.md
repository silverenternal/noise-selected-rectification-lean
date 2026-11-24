# Lean 补充材料图注与日志访问方案草案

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

> **Online Resource 1.** Lean 4 source companion checking selected exact fibre and residual identities, profile-cell geometry, Gaussian root-packing bounds, and posterior-law interfaces. The companion supports only the explicitly documented statements; it is not a formalization of the full article. Global analytical integration and the basin, scalar capture, parabolic path, crossover, entrance-time, branch-criterion, and parameter-window results are outside its stated coverage. Consult the archive README, module map, and coverage notes for exact statements and differences in conventions.

上述图注不声称补充附件中含现有缺失的日志，也不把后续条件根盒候选当成已被附件覆盖。附件内有些常数、管域约定和高斯归一化约定与主稿显示形式不同，最终图注与 Code Availability 均须保留必要限制。源附件 README 现有图注比上文简短，最终仍须逐项核对两处措辞是否准确相容。

## 方案 A：单独准备日志作为 Online Resource 2

**可执行草案，尚未获得负责人、作者或期刊门户确认：** 保留源候选作为 Online Resource 1，另从四份已核对的日志制作新的、明确标识 Online Resource 2 的最终证据 ZIP。该新包需要一份新 README，含最终核定的文章标题、目标期刊、完整作者、通讯作者单位和真实邮箱，以及：所伴随的 Online Resource 1 的文件名和 SHA-256、四份日志各自的日期/命令/哈希、两次运行的区别、覆盖限制和下面的解压说明。不能把当前内部审阅 ZIP 改名后直接当作已批准文件；新 ZIP 的 SHA-256 须在准备后重新计算。

正文中仅在两件资源都获得批准且门户接受这种安排时，加入：

> The source companion is provided in Online Resource 1. Its associated replay logs, including the historical files named in the source archive README, are supplied separately in Online Resource 2. To reconstruct the paths mentioned in that README, extract Online Resource 1 and then copy only the `verification/` directory from Online Resource 2 into the same directory.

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

**可执行草案，尚无已批准公开位置：** 保留源候选作为 Online Resource 1，由负责人选择可长期访问的公开归档位置，上传四份核对后的日志及明确的元数据/关联说明，记录持久 URL、版本、每文件 SHA-256 和访问日期。当前 GitHub 仓库为私有，不能作为公众已可访问的地址。实际上传或公开均未发生。

只有 URL 和访问方式真实建立、验证并获准后，正文/Code Availability 才可使用下列句式，且须替换方括号：

> The replay logs associated with the source companion in Online Resource 1 are available at [author-approved persistent URL]. The historical logs named in the source README can be placed under the extracted source archive's `verification/` directory as described at that location. The source archive SHA-256 and the individual log hashes are recorded there.

公开位置的说明需明确如何获得并逐个校验源 README 所列两份历史日志；如同时提供 2026-11-24 重放日志，须区分两次运行。实际 URL、访问权限和文件路径尚未知，故以上句式不可直接投稿。源 ZIP 本身不会因外部位置建立而自动获得这些文件，读者仍需按说明恢复目录结构。

## 两种方案均须先关闭的事项

1. 由用户选定方案，确认 Lean 附件是否作为 Online Resource 1、确切源 ZIP 哈希及范围；核对论文标题、作者、单位、通讯作者及最终邮箱。若元数据需改动源 ZIP，须重新计算哈希、检查修改范围、重建受影响证据并重新签核；不得沿用旧身份。
2. 核对作者对新增判据、参数窗和捕获层等结果的范围表述；现有附件不覆盖这些新内容。代码与数据可用性声明、正文引用、图注及投稿信应与实际选定方案一致。
3. 核实登录后的门户是否接受所选附件数量、文件类型及名称；逐个核对最终文件的文章及通讯元数据，并从实际拟上传文件检查读取、哈希和说明。根据 [QTDS 官方投稿指南](https://link.springer.com/journal/12346/submission-guidelines)，每份补充文件需含指定文章与通讯信息、在正文编号引用并有简明图注，且按收到版本发布。公开指南不证明本账户的实际门户槽位。
4. 取得用户对确切文件、范围及日志访问方式的签核，和全体作者对最终稿、声明与投稿的批准。没有这些记录时，继续标为待完成；不得对外发布或提交。
