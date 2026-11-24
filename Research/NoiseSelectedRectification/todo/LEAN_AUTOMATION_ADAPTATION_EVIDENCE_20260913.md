# Lean automation adaptation evidence (2026-09-13)

实现：`Research/NoiseSelectedRectification/P2LeanAutomationAdaptation.lean`。

定点命令（仓库根目录）：

```text
lake env lean Research/NoiseSelectedRectification/P2LeanAutomationAdaptation.lean
```

结果：通过。`#print axioms` 仅报告 `propext`、`Classical.choice`、`Quot.sound`，
无 `sorryAx`、用户公理或未检查外部定理。

自动化适配点：对中间的 `≤` 子目标运行 `exact?` 会给出候选（包括序关系自反
引理），但无法自动推断本项目定制引理的参数实例；`aesop` 对整个严格不等式
也无法推进。因此保留显式 `normalized_cell_tail_le_budget_tail` 与
`lt_of_le_of_lt` 组合，并记录自动化工具的边界。该结果仍处于 abstract `Spec`
budget 接口边界，不能替代 NSR-S geometry 到 budget 的证明。
