# Lean automation adaptation blueprint (2026-09-13)

目标：在现有 `P2UniformCellIntegralBudget` 抽象接口上，验证自动定理发现工具能
闭合一个实际的 tail 结论。候选策略是 `exact?`/`library_search` 先检索已有
`normalized_cell_tail_le_budget_tail`，再用 `aesop` 组合假设与严格不等式。

边界：该结果只重用已验证的 abstract budget 假设，不宣称从 NSR-S geometry
构造 budget；实现必须通过 kernel 检查且不得含 `sorryAx`。
