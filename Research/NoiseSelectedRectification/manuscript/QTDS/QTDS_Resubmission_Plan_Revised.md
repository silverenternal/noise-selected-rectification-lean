# QTDS 转投修订执行计划

> **INTERNAL PLANNING HISTORY — NOT FOR UPLOAD.** The canonical submission
> source is `../en/main.tex`; this document records earlier planning language
> and is not a synchronized manuscript.


## 从“高斯后验选择”到“非紧斜积系统的全局前像分支选择”

**适用稿件：** 当前英文源 `../en/main.tex`；当前投稿标题为
`Global Preimage Selection on Noncompact Fibres of Skew-Product Maps`
（原工作标题为 `Gaussian Posterior Selection on Noncompact Fibres with Uniformly Separated Roots`）  
**目标：** 在不增加新定理、不修改证明、不补数值实验的前提下，重构论文的学术定位与叙事，使动力系统问题成为主线，高斯概率测度成为分析工具。  
**预计周期：** 7 天，约 22–25 小时。

---

## 一、总判断与修改边界

### 1. 本轮不需要新增数学工作

本轮转投只进行以下工作：

- 重写标题、摘要、引言与结论；
- 调整主定理的呈现方式和章节标题；
- 统一术语，但不机械替换；
- 补充动力系统背景文献与研究定位；
- 调整关键词、MSC、图注及 Cover Letter；
- 弱化 Lean 在正文中的篇幅，将其保留为补充材料优势；
- 按目标期刊要求完成格式检查和投稿材料。

明确不做：

- 不增加 entropy、Lyapunov exponent、invariant measure、attractor、chaos、shadowing 等与现有问题无直接关系的内容；
- 不增加新定理、新引理、新证明或数值实验；
- 不为迎合动力系统期刊而虚构“长期动力学”意义；
- 不改变现有假设、结论、估计常数及证明结构；
- 不把概率语言全部删除，也不掩盖弱收敛是核心结论之一。

### 2. 新的论文身份

全文应围绕以下一句话组织：

> **A global selection theorem for noncompact preimage fibres of a skew-product discrete dynamical system, with a small-noise Gaussian measure used as the analytical selection mechanism.**

对应的中文理解是：

> 论文研究一个斜积离散动力系统的不动点一步前像。该前像由一个非紧余维一分支和可数个孤立余维二分支组成；小噪声高斯残差测度用于刻画这些前像分支之间的全局选择。

论文不是要声称研究一般的前向渐近动力学，而是突出以下特定问题：

- skew-product map；
- fixed point 的 one-step preimage；
- noncompact preimage fibre；
- mixed-codimension components；
- selection under vanishing perturbations；
- global tightness and prevention of escape。

### 3. 数学内容保持不变

核心对象仍为

\[
F_g(x,y)=\bigl(yg(x),y(y-1)\bigr),
\]

且

\[
F_g^{-1}(0,0)
=\mathbb R\times\{0\}
\cup\{(z,1):z\in Z_g\}.
\]

保留现有完整结果包：

- 非紧余维一分支与可数孤立余维二点的精确几何分解；
- 一致根分离、一致简单性和外部残差间隙；
- 归一化概率测度的弱收敛；
- 极限密度
  \[
  \frac{e^{-x^2/2}}{\sqrt{1+g(x)^2}};
  \]
- 孤立前像分支归一化后总质量为 \(O(\varepsilon)\)；
- 非紧尾部的 tightness/compact-containment 控制；
- escaping example 所说明的全局假设必要性；
- Lean 对基本 fibre/energy identities 的形式化核验。

---

## 二、建议采用的标题与元数据

### 首选标题

> **Global Preimage Selection on Noncompact Fibres of Skew-Product Maps**

优点：对象、现象和具体映射类型清楚，避免把一步原像结果误读为长期动力学结论；技术条件放入摘要和定理，不挤入标题。

### 备选标题

> **Global Selection of Noncompact Preimage Fibres in Skew-Product Discrete Dynamical Systems**

### 不建议

- 标题继续以 `Gaussian Posterior` 开头；
- 把 `with Uniformly Separated Roots` 强行放入过长的标题主干；
- 使用 `zero fibre` 却不在摘要中立即说明它是 \((0,0)\) 的一步前像；
- 使用会暗示已经研究迭代长期行为的标题。

### 建议关键词

1. skew-product dynamical systems;
2. noncompact preimage fibres;
3. global preimage selection;
4. small-noise asymptotics;
5. mixed codimension;
6. weak convergence.

### MSC 原则

- 以最贴合论文实际内容的动力系统分类为主；
- 保留 `60B10` 作为辅助分类，因为概率测度弱收敛是实质性结论；
- 可保留 `41A60` 作为渐近分析辅助分类；
- 不在未逐条核对 MSC 2020 官方说明前随意填写笼统的 `37-xx` 或 `39-xx`。

最终 MSC 应在投稿前根据最新版 MSC 2020 描述逐项确认，做到“动力系统为主、概率与渐近分析为辅”，而不是人为隐藏概率结构。

---

## 三、术语策略：降级 posterior，但不将其抹去

### 统一原则

问题不在于 `posterior` 一词本身，而在于它是否被写成论文的首要研究对象。

建议首次定义时写：

> **small-noise Gaussian residual measure (equivalently, the induced posterior measure)**

定义后优先使用：

- `small-noise measure`；
- `Gaussian residual measure`；
- `normalized residual measure`；
- 在确实讨论概率归一化、后验质量或贝叶斯解释时使用 `posterior measure`。

### 不做机械替换

| 原表达 | 建议处理 |
|---|---|
| Gaussian posterior theorem | global preimage-selection theorem under a Gaussian residual measure |
| posterior selection | global preimage selection / component selection |
| posterior tightness | tightness of the normalized small-noise measures |
| posterior mass | 保留；这是准确的概率概念，也可按语境写 normalized mass |
| posterior probability measure | 首次定义时保留，并说明其 residual-measure 角色 |
| Bayesian inverse problem | 引言背景中用一句话保留，不作为论文主线 |

任何替换都必须逐句判断，不能全文搜索后统一替换，否则容易造成数学含义不自然或术语不准确。

---

## 四、7 天执行安排

## Day 0：动力系统审稿人视角测试（约 1.5 小时）

### 任务

在修改正文之前，先用一页纸回答以下问题：

1. 删除标题和摘要中的 `Gaussian posterior` 后，主定理是否仍能清楚表述为一个动力系统前像选择定理？
2. 主定理第一句话能否先说明 map、fixed point、one-step preimage fibre 和 competing components？
3. 高斯测度在论文中究竟是研究对象、选择机制，还是证明工具？
4. 论文是否避免暗示已经研究 forward orbit、invariant set 或 long-time dynamics？
5. escaping example 是否已被解释为“缺乏一致全局控制时，归一化质量可能沿噪声序列逃逸”？

### 通过标准

- 前三问能够分别回答“是、能、选择机制兼分析工具”；
- 第四问回答“是”；
- 第五问能够在不改数学的情况下清楚说明。

如果未通过，只调整定位语句，不新增数学结果。

---

## Day 1：标题、摘要、关键词与 MSC（约 3 小时）

### 任务

1. 找到英文 LaTeX 主稿并确认可编译；中文 Markdown 仅作审阅镜像。
2. 确定标题，优先采用首选标题。
3. 将摘要重写为“对象—几何问题—分析工具—主要结论—必要性示例”的结构。
4. 更新关键词。
5. 核对并更新 MSC，保留概率弱收敛分类。

### 摘要工作稿

> We study global component selection in the one-step preimage of a fixed point for the two-dimensional skew-product map
> \[
> F_g(x,y)=(yg(x),y(y-1)), \qquad g\in C^3(\mathbb R).
> \]
> The fibre \(F_g^{-1}(0,0)\) consists of a noncompact codimension-one branch \(\mathbb R\times\{0\}\) and countably many isolated codimension-two preimages \((z,1)\), \(z\in Z_g\). We use a normalized small-noise Gaussian residual measure to quantify selection among these competing components. Under uniform separation of the roots, uniform local simplicity, and an exterior residual gap, we prove that the noncompact branch is globally selected. The limiting measure is supported on this branch and has density proportional to \(e^{-x^2/2}/\sqrt{1+g(x)^2}\), whereas the total normalized mass of the isolated preimages is \(O(\varepsilon)\). The proof combines uniform normal estimates, Gaussian packing of the root family, and explicit control of the noncompact complement. A smooth escaping example shows that local regularity of individual preimages does not by itself prevent loss of global tightness.

### 注意

- 摘要首句必须是动力系统问题；
- 不必完全避开 `measure`、`weak convergence` 或 `posterior`；
- 不写超出本文证明范围的普遍性声明；
- 最终字数按期刊当时的作者指南核对。

### 验收

- 标题不以 posterior 为中心；
- 摘要前两句明确 map、fixed point 和 one-step preimage；
- 高斯测度在第三句以后出现，并被表述为选择机制；
- MSC 与实际数学内容一致。

---

## Day 2：重写引言（约 5 小时，整项任务的重点）

### 建议的六段结构

**第一段：动力系统对象与核心问题**  
直接定义斜积映射，说明第二坐标映射 \(y\mapsto y(y-1)\)、不动点 \(y=0\) 及其前像 \(y=1\)，进而引出 \((0,0)\) 的一步前像 fibre。

可用工作句：

> We consider the skew-product discrete dynamical system \(F_g(x,y)=(yg(x),y(y-1))\). Rather than studying forward asymptotic dynamics, we investigate a global inverse-geometric question: how a vanishing perturbation selects among components of the one-step preimage of the fixed point \((0,0)\).

这句话很重要，因为它既建立动力系统联系，也诚实限定本文研究的是 preimage geometry，而不是长期迭代。

**第二段：非紧和混合余维造成的困难**  
解释非紧余维一分支与可数余维二点同时存在；局部 Laplace 计算不能自动给出全局归一化、可数求和与 tightness。

**第三段：高斯残差测度作为选择机制**  
定义其作用，一句话交代 Bayesian inverse-problem 背景，但不让该背景控制整段。

**第四段：三个可检查的全局条件**  
说明 uniform separation、uniform simplicity/local coercivity、exterior residual gap 分别控制：

- 根的局部有限性和高斯可和性；
- 所有孤立点共享的局部尺度；
- fibre 邻域之外不存在远端低能通道。

**第五段：主结果与机制**  
突出 \(\varepsilon\) 与 \(\varepsilon^2\) 的积分尺度差异，以及为什么可数孤立分支不能抵消多出的一个 \(\varepsilon\)。

**第六段：范围、相关工作与文章结构**  
清楚说明本文是一个显式、可验证的模型类，而非任意非紧 fibre 的一般理论；然后给出章节安排。

### 文献策略

- 补充斜积离散系统、前像结构或非紧动力系统背景文献；
- 保留 Stuart、Léger–Vialard 等作为概率/几何渐近工具来源；
- 引用必须服务于具体陈述，不能只为“增加动力系统味道”；
- 所有新增文献逐项核对作者、题名、期刊、年份、卷期页码或 DOI；
- 可优先选择权威专著和与本文问题直接相邻的文章，不强求引用目标期刊论文。

### 验收

- 引言第一段不出现“Bayesian posterior is the main object”式表述；
- 第一页能回答：研究什么 map、哪个 fibre、什么竞争、为何是全局问题；
- 明确说明本文不研究 forward long-time dynamics；
- 相关工作既不隐藏概率来源，也不把论文重新写成贝叶斯论文。

---

## Day 3：主定理、章节标题与全文术语（约 4 小时）

### 任务

1. 将章节 `Posterior and theorem` 改为例如：
   - `Small-noise selection measure and main theorem`；或
   - `Global preimage selection theorem`。
2. 将主定理标题改为：
   > **Global selection of the noncompact preimage branch**
3. 在定理开头先陈述 fibre 结构与选择结论，再陈述测度弱收敛和 \(O(\varepsilon)\) 估计。
4. 按“术语策略”逐处审阅 posterior 的出现位置。
5. 保留 `weak convergence`、`bounded-Lipschitz metric`、`tightness` 等准确概率术语。
6. 检查 section headings、remarks、corollaries 和交叉引用中的叙事一致性。

### 绝对限制

- 不改 theorem 的量词、假设或结论；
- 不改任何证明步骤和估计；
- 不为了新标题而把原本严格的概率陈述模糊化；
- 若新表述与现有公式不能逐项对应，恢复原数学表述，只修改前后的解释句。

### 验收

- 主定理可被动力系统审稿人直接识别为 global preimage-component selection；
- 概率结论仍精确完整；
- 数学 diff 仅涉及标题和解释文字，不涉及公式与证明实质。

---

## Day 4：图注、结论、参考文献与 Lean 补充材料（约 3.5 小时）

### 图 1

图注应优先说明：

- fibre 是 fixed point \((0,0)\) 的 one-step preimage；
- 粗线是非紧余维一分支；
- 点是 root-indexed isolated preimages；
- root cells 和 sheet tube 是证明中的物理分区；
- 图用于展示精确几何，不是数值证据。

### 结论

结论按以下顺序重写：

1. 回答 global preimage selection 问题；
2. 概括混合余维产生的尺度竞争；
3. 强调三个全局条件如何阻止 escape；
4. 说明 Gaussian measure 是量化选择的工具；
5. 对推广只写审慎的 future direction，不承诺未证明的一般理论。

### Lean

正文仅保留一句：

> Formal verification of the elementary fibre and energy identities is provided in the supplementary material.

Lean 不作为主贡献，也不删除；检查补充材料与正文版本一致。

### 验收

- 图注与正文使用同一套 `preimage branch/component` 术语；
- 结论不再以 posterior theorem 为第一身份；
- 新增参考文献全部真实且准确；
- Lean 不打断正文论证主线。

---

## Day 5：Cover Letter 与推荐审稿人（约 3 小时）

### Cover Letter 建议结构

1. 稿件题名及投稿类别；
2. 一句话描述斜积系统和一步前像 fibre；
3. 两句话概括非紧、混合余维及全局选择定理；
4. 说明 Gaussian measure 的功能；
5. 说明与期刊读者的相关性；
6. 标准原创性、未一稿多投和利益冲突声明。

### 核心工作段落

> This manuscript studies global component selection in the one-step preimage of a fixed point for a class of two-dimensional skew-product discrete dynamical systems. The preimage fibre contains a noncompact codimension-one branch together with countably many isolated codimension-two preimages. Under explicit uniform conditions on the profile, we prove that a vanishing-noise perturbation measure globally selects the noncompact branch and that the total normalized contribution of the isolated preimages is \(O(\varepsilon)\). The Gaussian measure is used as an analytical device to quantify the relative contribution of the competing preimage components.

### 语气限制

不要写：

- `This paper belongs to dynamical systems rather than Bayesian analysis.`
- `The paper perfectly fits the journal.`
- 对创新性或普适性无法证明的夸大表述。

### 推荐审稿人

- 选 4–6 位与 skew products、noncompact dynamics、inverse/preimage geometry 或 asymptotic measure selection 接近的学者；
- 核对近年论文、单位和公开邮箱；
- 排除合作者、同单位人员、近期共同作者及其他明显利益冲突；
- 不以“必须来自目标期刊作者群”为条件；
- 名单与理由单独成表，投稿系统要求理由时可直接使用。

### 验收

- Cover Letter 准确解释论文为何与动力系统读者相关；
- 没有贬低原先的概率表述，也没有辩解式语言；
- 推荐审稿人信息可核验且无明显利益冲突。

---

## Day 6：一致性、格式与编译检查（约 3 小时）

### 学术一致性检查

- `zero fibre`、`one-step preimage`、`preimage branch`、`component selection` 的用法一致；
- \(F_g^{-1}(0,0)\) 与简写 \(F_g^{-1}(0)\) 不混用，若采用简写须先定义；
- `fixed point` 只用于 \((0,0)\) 确为固定点的语境；
- `skew product` 的 base/fibre 解释前后一致；
- 不把一步前像选择误写为多步轨道、吸引子或不变测度结论；
- abstract、introduction、main theorem、conclusion、cover letter 的贡献表述一致。

### 技术检查

- 编译 LaTeX，消除 unresolved references、missing citations 和 overfull boxes；
- 检查图文件、补充材料、BibTeX 和交叉引用；
- 检查公式与原稿数学版本一致；
- 对比修改前后 PDF，确认没有意外删段或公式错位；
- 按投稿当日的期刊作者指南核对摘要、关键词、源文件、参考文献和补充材料要求。

### 验收

- PDF 无编译错误；
- 所有引用和图表可追踪；
- 数学内容零实质改动；
- 全文定位统一且没有“换皮过度”的痕迹。

---

## Day 7：最终审读与提交（约 2 小时）

### 提交前进行两轮快速审读

**第一轮：只读标题、摘要、引言首尾、主定理、结论。**  
确认它们讲的是同一个故事：noncompact preimage selection。

**第二轮：只搜索关键词。**  
搜索并逐条检查：

- posterior；
- Bayesian；
- dynamical system；
- preimage；
- fixed point；
- invariant；
- tightness；
- weak convergence。

目的是发现误删、误替换和无依据的动力系统术语。

### 提交材料

- LaTeX 源文件及依赖文件；
- 编译 PDF；
- 图文件；
- 补充材料；
- Cover Letter；
- 推荐审稿人信息；
- 标题、摘要、关键词、MSC 和作者元数据。

提交后保存稿件编号、系统确认页和确认邮件。

---

## 五、最终验收清单

### 定位

- [ ] 标题以 global preimage selection 为中心；
- [ ] 摘要首句从斜积离散系统出发；
- [ ] 引言第一页明确 one-step preimage fibre；
- [ ] 清楚限定本文不研究 forward long-time dynamics；
- [ ] Gaussian measure 被定位为选择机制和分析工具。

### 数学忠实性

- [ ] 未新增或删减任何假设；
- [ ] 未修改定理、引理、证明和估计的数学实质；
- [ ] 弱收敛、tightness 和 \(O(\varepsilon)\) 结论完整保留；
- [ ] escaping example 的功能被准确解释；
- [ ] 所有动力系统表述都能由现有映射和 fibre 几何直接支持。

### 术语与元数据

- [ ] 未机械删除全文 posterior；
- [ ] 首次定义说明 residual measure 与 induced posterior measure 的关系；
- [ ] 关键词兼顾动力系统、非紧几何和弱收敛；
- [ ] MSC 以动力系统为主，同时保留 `60B10` 和适当的渐近分析分类；
- [ ] 新增参考文献逐条核验。

### 投稿材料

- [ ] 图注和结论已完成重写；
- [ ] Lean 内容已移至补充材料主线之外；
- [ ] Cover Letter 未使用辩解式或过度营销语言；
- [ ] 推荐审稿人无明显利益冲突；
- [ ] LaTeX 编译、交叉引用和投稿格式全部通过。

---

## 六、停止条件：何时才需要考虑补数学工作

本轮主动修改不补数学。只有出现以下情形之一，才重新评估：

1. 目标期刊编辑或审稿人明确指出现有 theorem 与期刊范围不存在足够联系；
2. 重写过程中发现某个动力系统表述实际上需要尚未证明的迭代结论；
3. 现有证明在重新核对时暴露独立于转投定位的实质性缺口；
4. 期刊硬性要求当前稿件不具备的材料。

在这些情况出现之前，不提前增加 entropy、invariant measures、Lyapunov analysis 或数值实验。

---

## 最终执行结论

这次转投应被视为一次**学术身份与叙事次序的校正**，不是数学结果的扩建。最重要的改动是把论文从：

> a posterior theorem with an interesting fibre geometry

重构为：

> a global theorem on the selection of noncompact preimage components, proved using a normalized Gaussian residual measure.

只要标题、摘要、引言、主定理呈现、结论和 Cover Letter 全部围绕这一主线统一，同时诚实保留概率弱收敛的数学角色，现有定理体系足以支撑本轮转投，无需新增数学工作。
> **INTERNAL PLANNING HISTORY — NOT FOR UPLOAD.** The canonical submission
> source is `../en/main.tex`; this document records earlier planning language
> and is not a synchronized manuscript.
