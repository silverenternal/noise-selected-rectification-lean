# QTDS 转投稿件包：39 页与 Lean Online Resource 1

**结论：39 页不构成期刊指南层面的超限；Lean 补充材料已按你的要求转为当前候选路径，但尚待作者/Lean 负责人复核，不能冒称最终获批。**

## 39 页是否太长

我检查了 Springer 当前 QTDS 投稿指南及 8 篇近期论文的官方 PDF：页数为 **13、14、20、29、33、34、41、103**，中位数 **31 页**，6/8 篇不超过 41 页。39 页 A4 审阅稿偏长但在样本范围内；指南未列原始研究的最高页数或字数上限，不应只为了“凑短”删证明。样本 PDF 是最终排版，与你这份 A4 提交稿不是一页对一页可比。

## Lean 补充包

当前候选路径为 **Path A：准备 Online Resource 1**。主稿有明确引用与说明。Lean 包已包含95个项目源模块、模块图、覆盖边界、补充材料元数据 README 和 Lake 配置；干净源目录构建与受限 trusted-boundary 检查均通过。它仅覆盖所选 fibre/residual 恒等式、几何与后验接口，不形式化全局积分/DCT、exact basin、局部稳定、parabolic path、crossover 与 entrance time；若干常数/高斯归一化也不逐字相同。

文件候选为 `QTDS_Main_Manuscript_Source_Candidate.zip`（SHA-256 `a5a7397371887fa6ef2240a2ecca30f72c2a302f0594be7494ddf6aaad0d9c21`）、`QTDS_Online_Resource_1_Lean_Source_Candidate.zip`（SHA-256 `ee2b47cde0587a6319fffcae3b510f1aedbe3e81f7d0b9d92ffc3b6bb927278d`）和 `QTDS_Review.pdf`（SHA-256 `92e77c424d7aa301b0d217b24fac361840df51e93c956de5e625fc393e14b7aa`），最终应按投稿系统分别上传，不假设把 ZIP 作为主稿上传。

## 已补上的可客观缺口

- 主文中的两张摘要性 tabular 原先不是编号表、没有 caption。现已改为 Table 1/2，各自补了简短题注并在正文引用，满足 QTDS 表格编号/标题规则；主稿源 ZIP 已重建并从精确归档重编译三遍；39 页 A4，最终通过无未解析引用、无 overfull box 和 LaTeX/package 警告。Lean 精确归档于 2026-10-24 重放通过（8,750 jobs；2,369 项 trusted-boundary 检查）。
- 已从 PDF 检查图是单页矢量，字体均嵌入；摘要、六个关键词、表格、Online Resource caption、声明区和引用页均抽查。

## 仍需完成

- Lean 包已在全新解压目录通过构建（8,750 个 Lake jobs）；先核实本地缓存的 9 个依赖版本逐一匹配锁文件。Trusted-boundary checker 通过，检查 2,369 个 VPSP 声明，仅依赖 `propext`、`Classical.choice`、`Quot.sound`。日志保存在 `verification/`。仍需 Lean 工作流负责人复核并批准精确包哈希。
- 已按原投稿 PDF 同步四位作者、共同单位、通讯作者 Jiabin Yu、邮箱和 ORCID。仍需四位作者确认这些信息对当前稿件仍然适用，并提供/批准贡献、经费、利益冲突、数据可用性、AI 实质使用披露及全体作者批准。
- 最新版本 PDF 全页审阅、投稿当天检查 portal 上传槽。

逐篇页数、DOI 和阻塞项见 `SUBMISSION_CHECKLIST.md`。未通过作者与 Lean 负责人闸门前，候选包不能标成 final。
