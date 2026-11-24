# Lean 自动推导与定理发现调研（2026-09-13）

## 目的与边界

本记录响应自动推导/数学定理发现技巧调研，并在当前项目做一次可复现实验。自动化搜索给出候选证明项，不能替代人类 blueprint、假设核对、kernel 编译或全局桥接证明；本实验没有引入 `sorry`、用户公理，也没有把已有定理包装成新数学结果。

## 公开资料

- Lean 4 tactic 文档：<https://lean-lang.org/doc/reference/latest/Tactic-Proofs/Tactic-Reference/>；mathlib 扩展的搜索与 `aesop` 还应对照下方 Mathlib 文档。
- Mathlib tactic 文档：<https://leanprover-community.github.io/mathlib4_docs/Mathlib/Tactic.html>；`library_search`/`exact?` 通过环境中已有声明搜索候选项。
- Tao, *A slightly longer Lean 4 proof tour*：<https://terrytao.wordpress.com/2023/12/05/a-slightly-longer-lean-4-proof-tour/>；先写 blueprint，再拆成原子洞并并行填补，最终由 Lean kernel 判定。
- LeanDojo（论文与代码）：<https://leandojo.org/>；神经检索/证明搜索需要外部训练模型和数据管线，不是本仓库当前即可无配置运行的 kernel tactic。
- ReProver：<https://github.com/lean-dojo/ReProver>；可在配置好模型与 Python/LeanDojo 后本地推理，也支持训练与检索实验。无需为每次使用重新训练，但它不是当前 Lake 环境内置的 tactic。
- Lean Copilot：<https://github.com/lean-dojo/LeanCopilot>；可生成候选 tactic，但仍需 Lean 编译检查，且需要额外模型配置。
- AlphaProof 项目介绍：<https://deepmind.google/discover/blog/ai-solves-imo-problems/>；研究系统与外部模型，不是本项目可直接复现的 Lean 工具。

## 本地适配实验

新增 [`LeanAutomationDiscovery.lean`](../LeanAutomationDiscovery.lean)。实验选择 N1 已有固定切片导数范数原子 `norm_fderiv_inverseTangentSlice_apply`，用自动搜索发现其直接证明项：

```lean
 theorem norm_fderiv_probe ... := by
   exact?
```

实际命令（Lake 根目录 `/home/hugo/codes/noise-selected-rectification-lean`）：

```text
lake env lean Research/NoiseSelectedRectification/LeanAutomationDiscovery.lean
```

`exact?` 输出：

```text
Try this:
  [apply] exact norm_fderiv_inverseTangentSlice_apply data hclean x k
```

首次将建议替换为 `simpa using ...` 后同一命令成功。为保留可复现搜索，最终实验文件恢复了 `exact?`；正式数学证明仍在原模块中。另一个 `aesop_shell_probe` 用 `aesop` 完成简单命题壳。文件末尾的 `#print axioms` 输出：

```text
norm_fderiv_probe ... depends on [propext, Classical.choice, Quot.sound]
aesop_shell_probe ... depends on [propext]
```

这些均在项目允许的基础公理边界内。该实验只说明 proof-search 能缩短已存在原子的证明脚本；它没有发现 N1 缺失的非线性 injective area/coarea 等式，也没有改变 N1 状态。

## 适配建议

1. 每个 blueprint 原子完成类型/假设后，先运行 `exact?`、`apply?`、`aesop?`、`simp?`（必要时 `library_search`），把输出作为候选草稿。
2. 候选必须替换为稳定、可读的证明并运行定点 `lake env lean`；随后执行 `#print axioms`/trusted-boundary 审计。
3. 将搜索限定在当前 import 环境，避免把外部模型猜测当证据；LeanDojo/ReProver/LeanCopilot 只能作为未来候选生成器。
4. 对 area/coarea、后验极限等研究缺口，搜索失败只说明本次搜索未找到证明，不能据此断言库里没有定理、缺少假设或命题不成立。继续检查定义、尝试中间引理和反例。

状态：`passed`（本地工具调研与小实验）；对项目总 gates 没有升级作用。

## 数学 side-goal 搜索边界

为 N1 的 Jacobian 窗口取标量子义务，实验了
`(1 - δ) * μ ≤ μ`（`0 ≤ δ`, `0 ≤ μ`），最终用 `nlinarith` 编译通过。把该目标临时替换为 `exact?` 的原始日志是：

```text
error: `exact?` could not close the goal. Try `apply?` to see partial suggestions.
```

`apply?` 的试探候选未闭合该目标。最终实验文件直接保留
`fail_if_success exact?` 后接 `nlinarith`，因此同一命令可重放“搜索失败、算术成功”的检查，失败不会引入占位证明。
三个实验声明均有 `#print axioms`；本次复核 exit 0，输出保存在
[`LEAN_AUTOMATION_DISCOVERY_CHECK_20260913.log`](LEAN_AUTOMATION_DISCOVERY_CHECK_20260913.log)。

## 已获取的来源与工具选择

主 agent 实际获取了 Lean 官方 tactic reference、Lean Copilot、ReProver、
LeanDojo 官方 README，四个请求均 HTTP 200。原文、URL、字节数和 SHA-256
保存在 [`output/lean_automation/source_manifest_20260913.json`](../output/lean_automation/source_manifest_20260913.json)。
上方 AlphaProof 链接仅作研究背景，本次没有安装或复现该系统。

当前项目工具链是 `leanprover/lean4:v4.32.1`。Lean Copilot 官方 README
提供 `suggest_tactics`、`search_proof`（与 aesop 组合）、`select_premises`；
后者的默认检索库是一个固定 mathlib 快照，不能假定它已经索引本项目新声明。
其本地使用需要匹配 Lean 版本的依赖、原生运行库及下载的模型。
本次实际适配选择项目已有 tactics，没有安装这些外部模型。

## 当前项目的执行配方

| 子任务 | 首选方法 | 验收方式 |
|---|---|---|
| 查找已存在的导数/测度引理 | `rg` 定义与签名，再用 `exact?` / `apply?` 试探 | 保存原始搜索源、建议和最终定点检查 |
| 几何界中的实数代数 | 显式提供非负性，使用 `positivity` / `ring` / `nlinarith` | 校验具体 Lean 目标，不能把代数结果当作 area 公式 |
| 点态/几乎处处/积分量词转换 | 人工或 agent 先列量词，再选择 `filter_upwards`、`ae_all_iff`、测度单调性 | 核对零测集是否依赖参数 |
| 研究级命题发现 | 提出明确候选，先测 regular Gaussian/零维/无限重数边界，再拆证明图 | 反例和正面结果都必须保留准确范围与 kernel 证据 |

本轮的真实适配案例是 `P2GaussianPhysicalEnvelopeObstruction.lean`：检查
“固定物理域统一可积上界”时，普通 Gaussian 给出反例；为修复参数相关的
零测集漏洞，改用可数有理噪声并证明 `1/t` 下界。Lean 的代数与可积性
API验证了这些步骤。这是 agent 推导与形式化的协作结果，并非声称
`exact?` 独立发现了整条反例定理。
