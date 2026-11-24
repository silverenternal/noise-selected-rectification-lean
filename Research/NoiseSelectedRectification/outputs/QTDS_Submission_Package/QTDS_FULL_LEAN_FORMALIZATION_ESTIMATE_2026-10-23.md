# QTDS 全文 Lean 形式化：覆盖审计与工时估算

**结论：全稿不能在 2 小时内严谨补完。** 按“不引入 `sorry`、公理化论文结论或削弱原命题；保留文章量词、假设和常数，并能从冻结 Lean/Mathlib 环境重建”的标准，当前估计约 **190–400 人时**（约 5–10 个 40 小时工作周），区间很宽。未在本轮新增 Lean 定理：把部分完成包装成“全文已形式化”会误导投稿人和审稿人。

## 盘点口径

检查对象是当前 canonical source `manuscript/en/main.tex`，不是旧 Markdown 镜像。LaTeX 结构盘点得到：

- 主稿 2,721 行；
- 36 个 theorem-like 声明块：11 个 theorem、5 个 lemma、11 个 proposition、9 个 corollary；
- 35 个显式 `proof` 环境；
- 157 处 display-math / align 类展示公式。

这不是“36 个都要从零证明”的意思：一些命题/推论共享引理，且现有 Lean 包已覆盖若干证明组件。但“全文形式化”至少要求每个正式声明与原稿对应，证明依赖闭合，并说明与原常数/归一化约定的一致性；仅编译现有包不满足这一标准。

## 当前 Lean 包实际覆盖

Online Resource 1 候选包有 11 个 manuscript-facing 入口，以及 95 个项目内 Lean 源模块的闭包。干净解压后 `lake build` 通过 8,750 个 jobs；scoped trusted-boundary 检查通过，覆盖 2,369 个 `VPSP` 声明，只允许 `propext`、`Classical.choice`、`Quot.sound`。锁定的 9 个依赖 revision 均已逐项与本地缓存校验。

它主要覆盖：

- 一步前像与 residual/energy 的代数恒等式；
- 根集的分离、可数性及 Gaussian packing；
- sheet/root tube 的部分几何、导数与质量接口；
- sheet evidence、posterior/BL law 的若干接口与极限。

**95 个模块不是 95 个文章结论**；其中闭包含通用有限维 tube / Gaussian / posterior 组件。构建通过证明这些已纳入模块可编译，不证明它们与主稿每条分析论证逐项等价。

## 全文形式化主要缺口

Coverage note 已明确承认：完整的 global dominated-convergence / integration 证明不在包内；若干外部间隙常数、隔离 tube 常数、Gaussian prior 归一化及公共半径选择也与正文不完全相同。另有以下主稿结论没有按 `F_g(x,y)=(yg(x),y(y-1))` 的准确陈述与证明形式化：

- **动力学基础：**局部渐近稳定、受控矩形统一收敛率、精确 basin `R × (-1,2)`；
- **长期离散轨道：**sharp parabolic `n y_n² → 1/2`、偶/奇向量极限及有限捕获例外集；
- **时间—噪声极限：**normal-coordinate joint law、finite-time pushforward、crossover / flow path、supercritical diagonal 与双奇偶路径；
- **首达结论：**sub-noise first-entrance 以及 shrinking-base entrance-time law；
- **剩余部分：**周期 admissibility 引理、非周期例子、scalar sharpness calibration、精确常数桥接、附录 basin-entry / post-entrance 估计。

仓库中存在 `GaussianRadialTwist*`、`Hermite*` 等名称相近的 Lean 模块，但它们研究的是其他高斯/radial-twist 模型，不能据名称相似算作上列 `F_g` 轨道结果的形式化。

## 工时拆分（计划级估计，不是实测速度）

| 工作包 | 估计人时 | 主要原因 |
| --- | ---: | --- |
| 冻结声明清单、定义与文章—代码映射 | 8–16 | 将 36 个声明按原量词/常数逐项签名；固定可形式化边界 |
| 把现有 selection 组件闭合成正文同常数的定理 | 40–80 | 全局非紧尾部、物理分解、DCT/可测性/归一化及常数差异 |
| normal-coordinate law 与主 selection 之间的概率桥接 | 20–50 | joint limit、pushforward、tail/tightness 及文章弱收敛定义 |
| 离散动力学基础与 sharp parity | 35–70 | basin、exceptional set、两步递推渐近、向量极限和统一界 |
| crossover、整段路径、supercritical diagonal/path | 45–100 | 离散到 ODE 的紧区间误差、奇偶插值、多个极限尺度与概率传递 |
| entrance laws、补充附录、profile/sharpness 示例 | 25–55 | 首达时证明、显式 tails、周期与非周期构造及常数核对 |
| 文章逐项复核、可信边界、干净构建与审稿修订 | 15–30 | statement correspondence、axiom audit、可复现发布与修改轮次 |
| **合计** | **188–401** | 约为 **190–400 人时** |

此区间假设现有 Mathlib 基础代码可复用、作者负责数学陈述核对；不含逐项重做数学证明、攻克新的数学障碍或 Lean 版本迁移。若要求“全文中每个展示公式与文字中的辅助断言也有单独 Lean 对应”，工作量还会增加。

## 2 小时能做什么

2 小时可以完成一项边界明确的小任务，例如：把 36 个声明整理成逐条 claim-to-module matrix，或形式化一个已由现成库支持的初等等式并验证。它远不足以实现全稿；目前最耗时的缺口集中在新动力学理论与 global measure assembly，而不是包装/构建。因此本轮没有添加一个无关的示范 lemma 来冒充全稿进度。

建议将全文形式化拆成独立阶段，先以 **精确 basin + local stability + 两步 scalar parity 极限** 做 PoC；通过后再做 crossover/path，最后回头补全球选择定理的全常数闭环。当前 Online Resource 1 仍然准确地只能作为“选定结论的 Lean companion”，不能标作“全文形式化”。

## 对 QTDS 投稿的实际影响

按 2026-10-23 核对的 [QTDS 官方投稿指南](https://link.springer.com/journal/12346/submission-guidelines)，**没有要求数学稿必须用 Lean（或其他证明助手）形式化，更没有要求每条 theorem 都机器验证**；所以“尚未 Lean 形式化全文”本身不是投稿资格缺陷，也不是行政退稿理由。正常的完整书面证明仍是稿件的核心，审稿人会按数学证明质量评价。

Lean 补充文件属于可选的 Supplementary Information。指南规定，若提交补充文件，则主文必须明确引用它为 `Online Resource` 并配简短 caption；每个补充文件需提供文章题名、期刊名、作者姓名、单位和通讯作者邮箱等元数据。`.tex` 是可接受的专用格式，多个文件可以 ZIP 打包。因而当前部分 Lean companion 可以作为“检查了哪些接口、哪些没有检查”的补充资源提交，条件是标题页/README 与主文逐字保持真实一致；它不会自动使未形式化的分析与动力学结论变成机器验证结果。

真正的投稿行政阻塞仍是指南明确要求的事项：可编辑主稿源文件、通讯作者有效邮箱、投稿界面中的作者贡献与竞争利益信息、原创研究的数据可用性声明，以及全体作者/机构的提交批准和原创/未并投承诺。当前作者邮箱和声明尚未确认；**这些比“Lean 覆盖不全”更直接影响稿件是否被接收为完整投稿**。