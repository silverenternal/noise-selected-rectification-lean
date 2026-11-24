# 当前创新边界与声明一致性核对（2026-09-13）

本节点核对当前 `P2_INDEPENDENT_CLAIM.md`、`P2_N0_COMPARATOR_MATRIX.md`
与最新 G1 来源证据，只修正当前两份文档。没有重新检索论文、改写历史来源
记录、修改 Lean、ledger 或 JSON，也没有关闭 G1 gate。

## 当前可支持的三个不同层次

| 层次 | 当前可说 | 当前不能说 |
| --- | --- | --- |
| 项目中新证明的形式化结果 | 已新增并聚焦验证的实际法向导数 Gram、法向高斯积分、切向 Jacobian 及逐切片消去等声明，在各自明确条件下由 Lean kernel 检查 | 编译成功便意味着全球 NSR-S 目标完成，或证明内容在数学史上首次出现 |
| 潜在论文级理论贡献 | 候选贡献是从 literal F-side 几何与单一 `G_q` 推导实际全局积分预算和非 proper、可数、变余维后验选择 | 仅把已给定的可求和图册预算接到 DCT/归一化上，就足以建立这一创新；目前已完成完整目标 |
| 数学首次发现 | 当前没有经完整一手文献比较支持的 firstness 结论 | 未检索到相同表述、某个源无法下载、项目中新建 Lean 文件，都是首创的证明 |

局部高斯积分、平方换元、Gram/Fixman 因子、可求和控制与后验归一化都有
经典数学来源。项目完成它们的实际几何实例和形式化连接是可核验的工作进展，
其价值不应通过把经典成分称作首创来表达。全局 `G_q` 到实际物理尾项的
推导与一般 NSR-S 后验极限定理仍是未证目标。

## Minea–Păltănea：已核验的修正

依据
`G1_MINEA_PALTANEA_PRIMARY_RECOVERY_20260913.md` 和
`G1_2_MINEA_MAJORANT_TRANSLATION_BLUEPRINT_20260913.md`：

- 一手 PDF 已从 Internet Archive 恢复，其来源和 SHA-256 已存档。
  Theorems 1–3 已按正文和渲染页面审查，当前不能继续使用缺失源文本作为
  该行的证据障碍。
- Theorem 3 的加权连续测试函数极限与正的极限分母，经相除即可给紧区间
  上的真实归一化后验弱收敛，因此也给 BL 收敛。Theorem 1 存在 B 端点项时，
  应在分子和分母同时保留它。
- 因而 charter 原先把“genuine posterior BL law”单独列为 NSR-S 必须新增
  的内容不正确，已改为真正未决的 literal `G_q`/实际图册积分预算和几何
  范围比较。
- 源文已有共同逆坐标窗口上的可求和 Jacobian majorant。新的结论不能仅靠
  将它改名为 envelope 来区别；具体 intrinsic 条件到它的推导尚未证明。

`G1_2_LITERAL_TRANSLATION_STATUS_20260913.md` 还明确：裸的、无限制的
“存在某个可求和 envelope”等价已证明，不能拿它作严格分离见证。对原物理
坐标强行要求过强的逐点高斯 envelope 的路径已被反例否定；当前合适目标是
rescaled-normal envelope 或实际 cell-integral budget。

## Ievlev：现有证据不足以支持强否定

依据 `G1_IEVLEV_SOURCE_RECOVERY_20260913.md`：

- 两个次级服务核对了题名、arXiv ID `2608.02626` 与作者 Pavel Ievlev。
  Indexed abstract 描述 compact minimum set 和 supplied adapted
  normal-cell disintegration。
- 没有取得 primary PDF/theorem text。元数据响应的哈希不是论文哈希。
  历史 Assumptions 2.1/2.3、Theorem 3.23 及精确有限 `C2` 分层假设没有被
  当前获取的原始资料验证。
- 矩阵原正文的四个强 “No” 与末尾的来源限定相冲突；现均改为 theorem-level
  unresolved。尤其不能由“scalar Laplace integral”这个标签直接否定后验
  推论，Minea 行已经展示了这种逻辑错误。
- 次级识别支持这是一项相关结构比较对象；既不证明其全文覆盖 NSR-S，
  也不证明其全文不覆盖。来源暂不可用更不构成 firstness 证据。

部分历史汇总仍保留较强的 Ievlev 表述；本次不重写它们。当前 charter 和
矩阵采用最新来源限定，不能把旧汇总的措辞当成补充一手证据。

## 文档更改与核验

1. Charter 移除“已经通过全部 theorem-level comparator”和“没找到 exact
   source 就是 non-subsumption finding”的表述，明确 G1 尚未完成。
2. 同步 Minea 后验后果、Ievlev 证据等级及 archived primary 链接；把推广条件
   的含糊 uniform envelope 改为实际 cell-integral budget/rescaled-normal
   envelope。
3. 区分完整 paper-level target 与项目内已证明声明；允许准确说“项目中新证明”，
   不允许将其升级为已证完整目标或数学首次发现。
4. 矩阵来源边界更新为 2026-09-13，移除对所有来源都已 primary-verified 的
   总括表述。其他比较行沿用其已有来源范围，本次未重新审查其全文。

验证采用来源文档逐项对照、当前文档 diff 与链接存在性检查。文档更正不需要
Lean 重编译，也不改变任何 gate 或执行状态。
