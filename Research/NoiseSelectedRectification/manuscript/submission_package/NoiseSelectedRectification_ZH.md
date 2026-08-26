# 具有一致分离根的非紧纤维上的高斯后验选择

**李雨果（YuGuo Li）**  
China Jiliang University, 258 Xueyuan St, Xiasha Higher Education Park, China  
ORCID: <https://orcid.org/0009-0000-5206-9403>
> 完整中文审阅镜像由 `docs/formal_architecture_lean4/Research/NoiseSelectedRectification/manuscript/zh/main.tex` 自动导出。不得脱离 LaTeX 源码独立修改本文件。

## 摘要

本文证明非线性族 $$F_g(x,y)=\bigl(yg(x),y(y-1)\bigr)$$ 所诱导的小噪声高斯残差后验，其中 $g$ 为 $C^{3}$ 函数：其零点集一致分离、在每个根附近一致简单，并在根邻域外具有正的残差间隙；定理不依赖周期性假设。零纤维同时包含一个非紧余维一分支和可数无穷多个余维二点。主定理讨论真实、已归一化的环境后验，而不是未归一化拉普拉斯系数：后验选择余维一分支，其极限密度正比于 $e^{-x^{2}/2}/\sqrt{1+g(x)^{2}}$。核心工作不是重述局部余面积因子，而是从 $F$ 侧的一致分离、显式残差几何与高斯先验推出实际区域分配、可数根族的高斯可和性和补集估计。平滑逃逸反例说明，仅有局部正则性不能替代该全局控制。


**关键词：** 高斯后验；拉普拉斯渐近；非紧纤维；余面积权重；有界 Lipschitz 收敛。

**2020 数学主题分类：** 41A60；60B10。

# 问题与目标

高斯残差后验自然出现于带噪观测约束 $F(z)=0$ 的贝叶斯逆问题：当零纤维是紧致且正则的流形时，经典几何拉普拉斯方法给出带法向 Jacobian（或余面积/Fixman）权重的极限面测度。真正的困难在于非紧零纤维：它可以包含无穷多个局部正则分支，而局部渐近计算本身并不能保证这些贡献在归一化后验下形成紧的概率律。

本文选取一个可以完全解析的最小模型来刻画这一全局竞争。因子 $y(y-1)$ 同时产生非紧分支 $y=0$ 与由根索引的孤立分支 $y=1$，从而使不同法向余维的后验竞争可被直接比较。图 1 给出命题 1 中具体非周期剖面函数的精确几何，仅用于说明而非作为数值证据。令 $g:\mathbb{R}\to\mathbb{R}$ 为 $C^{3}$ 函数，$Z_g=g^{-1}(0)$ 非空。对每个 $x\in\mathbb{R}$，记 $\operatorname{dist}(x,Z_g):=\inf_{r\in Z_g}|x-r|$。假设存在 $d,c,\rho,\eta>0$，其中 $\rho<d/4$、$\rho\le1/4$，使得不同 $r,s\in Z_g$ 满足 $|r-s|\ge d$，每个根附近 $|g(r+u)|\ge c|u|$（$r\in Z_g,\ |u|\le\rho$），且对每个 $x\in\mathbb{R}$， $$\operatorname{dist}(x,Z_g)\ge\rho\quad\Longrightarrow\quad |g(x)|\ge\eta.$$ 这些均是对实际残差的可检查 $F$ 侧条件，不含图册、后验尾部或极限律。则

$$F_g^{-1}(0)=\{(x,0):x\in\mathbb{R}\}\cup\{(z,1):z\in Z_g\}.$$

图中的零纤维及物理区域分配正是后续证明所使用的对象。

<figure id="fig:fibre-selection-zh">
  <img src="figures/fibre_selection_zh.svg" alt="零纤维的几何及选择非紧分支的法向积分尺度。" />
  <figcaption><strong>图 1.</strong> 一个显式非周期剖面函数及精确残差几何。（a）可容许剖面函数 $g_a(x)=(1+\tfrac14\tanh x)\sin x$ 满足 $Z_{g_a}=\pi\mathbb Z$，但其正负无穷远处振幅不同，因而并不周期。（b）精确能量 $|F_{g_a}(x,y)|^2$ 的等高线及其零纤维：粗线为非紧分支 $S=\mathbb{R}\times\{0\}$，实点为孤立点 $(z,1)$，虚线矩形为典型的互不重叠物理根单元 $I_z$，阴影条带为 $T=\{|y|\le1/2\}$。因此，该图记录了解析估计所作用的模型特定几何；后验选择结论本身仍由下文的法向形式与非紧装配论证严格证明。</figcaption>
</figure>

因此一个余维一的非紧分支与可数个余维二点竞争。这一类严格包含周期函数的特例（即若 $g$ 为周期函数、每一周期内有有限且非空个零点且均正则，则满足本假设），但不声称任意非紧纤维都满足同一结论。

令 $$\varphi_2(x,y)=(2\pi)^{-1}e^{-(x^{2}+y^{2})/2},\quad
 \mu_{g,\varepsilon}(A)=\frac{\int_A\varphi_2(z)e^{-|F_g(z)|^{2}/(2\varepsilon^{2})}dz}
 {\int_{\mathbb{R}^{2}}\varphi_2(z)e^{-|F_g(z)|^{2}/(2\varepsilon^{2})}dz}.$$ 这是实际后验定义，不使用分支标签或替代测度。

::: {#lem:periodic-admissible-zh .lemma}
**引理 1** (周期剖面函数属于该类). *设 $g\in C^3(\mathbb{R})$ 是 $L$-周期的。若 $g$ 在 $[0,L)$ 内有有限个非空零点，且每个零点均为简单根，则存在 $d,c,\rho,\eta>0$ 使其满足上述三个 $F$ 侧条件。*
:::

::: proof
*证明。* 一个周期内不同根的最小间距为正，周期延拓即给出 $d>0$。有限个根处导数均非零，故由连续性可取共同邻域半径和共同下界 $|g(r+u)|\ge c|u|$。取 $\rho$ 小于该半径及 $d/4$。一个周期内删去这些 $\rho$ 邻域后的集合紧且不含零点，$|g|$ 的正最小值可取为 $\eta$；周期性将该间隙延拓到实轴。 ◻
:::

#### 为何主定理不假设周期性。

上引理只是验证假设的方便方式。后续证明既不使用周期，也不使用基本区间，只使用三个明确的 $F$ 侧条件。因此，任何可直接核验这些条件的非周期剖面函数均属于同一结论范围。

# 具体非周期剖面函数与假设的范围 {#sec:examples-zh}

周期验证引理很方便，但不能代表主定理的全部范围。下面的基本例族明确展示无周期性内容，也说明三个 $F$ 侧条件为何是全局条件，而不是局部隐函数论的另一种写法。

::: {#prop:aperiodic-family-zh .proposition}
**命题 1** (一个非周期可容许例族). *设 $a\in C^3(\mathbb{R})$ 且对所有 $x$ 有 $0<m\le a(x)\le M<\infty$，令 $$g_a(x)=a(x)\sin x.$$ 则 $g_a$ 满足 $F$ 侧条件。特别地， $$a(x)=1+\tfrac14\tanh x$$ 给出一个可容许的非周期剖面函数。*
:::

::: proof
*证明。* 零点集为 $Z_{g_a}=\pi\mathbb Z$，故可取 $d=\pi$。取 $0<\rho<\min\{\pi/4,1/4\}$。对任意 $r\in\pi\mathbb Z$ 和 $|u|\le\rho$，初等不等式 $|\sin u|\ge(2/\pi)|u|$ 给出 $$|g_a(r+u)|=a(r+u)|\sin(r+u)|\ge\frac{2m}{\pi}|u|.$$ 若 $\operatorname{dist}(x,\pi\mathbb Z)\ge\rho$，则 $|\sin x|\ge\sin\rho$，故 $$|g_a(x)|\ge m\sin\rho.$$ 因此可取 $c=2m/\pi$、$\eta=m\sin\rho$。所给 $a$ 光滑、上下均有正界，且在 $-\infty$ 与 $+\infty$ 的极限不同，故不可能周期。 ◻
:::

这一例族表明，周期根排列并非必需；关键在于对所有根同时成立的物理半径，以及根邻域外的残差间隙。单个根正则并不能推出共同强制性常数：一列正则根的斜率可以趋于零。第 [10](#sec:sharpness-details-zh){reference-type="ref" reference="sec:sharpness-details-zh"} 节的逃逸例正是这一现象。类似地，局部图册也不能排除远离零纤维但残差趋近于零的低能通道。

主定理类有两种等价但互补的读法。其一，它是残差类：所有条件都可在构造后验前直接检查，不包含根的枚举、可和权重或紧性结论。其二，它是一类非紧纤维：其中有一个被选中的余维一分支及可数个竞争余维二分支。标准高斯先验随后导出后者所需的可和权重；若替换先验，必须重新核验这一步，而不能把它藏在剖面函数的定义里。

# 主定理

定义 $$q_g(x)=\frac{e^{-x^{2}/2}}{\sqrt{1+g(x)^{2}}},\qquad
 \int\phi\,d\nu_g=
 \frac{\int_\mathbb{R}\phi(x,0)q_g(x)dx}{\int_\mathbb{R}q_g(x)dx}.$$

令 $\rho$ 为上述共同物理半径，并记 $I_z=(z-\rho,z+\rho)\times(1-\rho,1+\rho)$（$z\in Z_g$）。 全文记未归一化证据密度为 $$p_\varepsilon(z)=\varphi_2(z)e^{-|F_g(z)|^{2}/(2\varepsilon^{2})}.$$

::: {#thm:periodic-selection-zh .theorem}
**定理 1** (一致分离剖面函数的后验选择). *对每个满足上述 $F$ 侧条件的 $C^{3}$ 剖面函数 $g$（不要求周期性），可选取这些单元使 $$\mu_{g,\varepsilon}\xrightarrow[\varepsilon\downarrow0]{\mathrm{BL}}\nu_g,$$ 且 $$\mu_{g,\varepsilon}\!\left(\bigcup_{z\in Z_g}I_z\right)=O(\varepsilon)
 \qquad(\varepsilon\downarrow0).$$ 隐常数与小噪声阈值仅依赖于 $g$。换言之， 对任意有界 Lipschitz 函数 $\phi$， $$\int\phi\,d\mu_{g,\varepsilon}\to
 \frac{\int_\mathbb{R}\phi(x,0)e^{-x^{2}/2}(1+g(x)^{2})^{-1/2}dx}
 {\int_\mathbb{R}e^{-x^{2}/2}(1+g(x)^{2})^{-1/2}dx}.$$*
:::

## 证明结构与四个中间结果

证明在证据自然尺度 $\varepsilon$ 上分为四步：首先，分支管在法向缩放后收敛到带余面积权重的一维积分；其次，每个根单元的质量为 $O(e^{-z^2/4}\varepsilon^2)$，并由高斯装填对可数族求和；第三，字面意义上的物理外部间隙使剩余补集指数小；最后，正的一阶分支极限完成归一化、一致紧性和有界 Lipschitz 收敛。将这四步单独陈述，避免把局部估计或可数求和假设隐藏在归一化论证中。

::: {#lem:sheet-scaling-zh .lemma}
**引理 2** (分支管缩放极限). *对任意有界连续函数 $\phi$ 及 $T=\{|y|\le1/2\}$，有 $$\varepsilon^{-1}\int_T\phi p_\varepsilon\longrightarrow
(2\pi)^{-1/2}\int_\mathbb{R}\phi(s,0)
\frac{e^{-s^2/2}}{\sqrt{1+g(s)^2}}\,ds.$$*
:::

::: {#lem:root-cells-zh .lemma}
**引理 3** (可数根单元贡献). *存在常数 $C_g>0$，使任意 $z\in Z_g$ 和 $\varepsilon>0$ 都满足 $$\int_{I_z}p_\varepsilon\le C_g e^{-z^2/4}\varepsilon^2.$$ 从而 $\int_{\bigcup_{z\in Z_g}I_z}p_\varepsilon=O(\varepsilon^2)$。*
:::

::: {#lem:exterior-suppression-zh .lemma}
**引理 4** (物理补集压制). *对 $T=\{|y|\le1/2\}$，有 $$\int_{T^c\setminus\bigcup_{z\in Z_g}I_z}p_\varepsilon
\le e^{-e_\rho/(2\varepsilon^2)}=o(\varepsilon).$$ 若被积式再乘有界测试函数，该估计仅需乘以其上确界。*
:::

::: {#prop:posterior-assembly-zh .proposition}
**命题 2** (归一化、紧性与后验装配). *前三个结果推出 $$\varepsilon^{-1}Z_{g,\varepsilon}\longrightarrow
A_g=(2\pi)^{-1/2}\int_\mathbb{R}\frac{e^{-s^2/2}}{\sqrt{1+g(s)^2}}\,ds>0,$$ 且 $\mu_{g,\varepsilon}\to\nu_g$ 弱收敛，因而有界 Lipschitz 收敛。对任意充分小的 $\varepsilon_0>0$，族 $\{\mu_{g,\varepsilon}:0<\varepsilon\le\varepsilon_0\}$ 一致紧，并且 $$\mu_{g,\varepsilon}\!\left(\bigcup_{z\in Z_g}I_z\right)=O(\varepsilon).$$*
:::

# 由剖面函数假设导出的几何

Lean 已验证如下精确能量恒等式： $$\begin{aligned}
 |F_g(s,h)|^{2}&=h^{2}\bigl(g(s)^{2}+(h-1)^{2}\bigr),\\
 |F_g(z+u,1+v)|^{2}&=(1+v)^{2}\bigl(g(z+u)^{2}+v^{2}\bigr),\quad z\in Z_g.
\end{aligned}$$ 第一式在 $|h|\le1/2$ 时不小于 $h^{2}/4$。

显式记 $$e_\rho=\min\{\rho^{4},(1-\rho)^{2}\eta^{2}\}>0.$$

::: {#lem:periodic-geometry-zh .lemma}
**引理 5** (一致单元、高斯装填与物理外部间隙). *共同半径 $\rho$ 使所有 $I_z$ 两两不交、与 $S=\mathbb{R}\times(-\rho,\rho)$ 不交，且 $$|g(z+u)|\ge c|u|\qquad(z\in Z_g,\ |u|\le\rho).$$ 此外，对所有 $$(x,y)\notin S\cup\bigcup_{z\in Z_g}I_z$$ 均有 $|F_g(x,y)|^{2}\ge e_\rho$。 另外， $\sum_{z\in Z_g}e^{-z^{2}/4}<\infty$。*
:::

::: proof
*证明。* 共同半径满足 $\rho<d/4$，故各单元两两不交，局部下界正是 $F$ 侧的一致强制性。每个单位区间至多包含 $\lceil1/d\rceil+1$ 个根，故 $$\sum_{z\in Z_g}e^{-z^{2}/4}\le
(\lceil1/d\rceil+1)\sum_{k\in\mathbb Z}e^{-((|k|-1)_+)^{2}/4}<\infty.$$ 这一步从物理间距和高斯先验推出、而非假设可数和。 对任意 $(x,y)\in\bigl(S\cup\bigcup_{z\in Z_g}I_z\bigr)^{c}$，若 $|y-1|\ge\rho$，则因 $|y|\ge\rho$ 有 $|y(y-1)|^{2}\ge\rho^{4}$；若 $|y-1|<\rho$，则 $|y|\ge1-\rho$，且属于该补集意味着所有 $z\in Z_g$ 都满足 $|x-z|\ge\rho$，故 $|yg(x)|^{2}\ge(1-\rho)^{2}\eta^{2}$。这显式证明外部间隙，而非依赖模糊的紧性分类；也给出真实区域分配，而非重叠图册的形式求和。 ◻
:::

#### 一致分离的作用。

一致分离是导出高斯装填界 $\sum_{z\in Z_g}e^{-z^{2}/4}<\infty$ 的几何输入；但它本身并不充分，以上证明还使用了统一的局部强制性与外部残差间隙。命题 [5](#prop:escaping-sharpness-zh){reference-type="ref" reference="prop:escaping-sharpness-zh"} 表明，即使整数零点集仍一致分离，若失去这种统一残差控制，全局后验紧性仍可失败。

# 法向 Jacobian 与证据尺度选择 {#sec:selection-mechanism-zh}

主定理中的极限密度并非以启发式余面积权重预先规定，而可从实际残差直接读出。其导数为 $$DF_g(x,y)=\begin{pmatrix}yg'(x)&g(x)\\0&2y-1\end{pmatrix}.$$ 在分支点 $(s,0)$，该矩阵秩为一，唯一非零奇异值为 $$J_S(s)=\sqrt{1+g(s)^2}.$$ 因此局部法向坐标会提示"先验除以 $J_S$"的权重。下面的分支管引理则对真实环境后验严格证明这一提示，包括归一化常数及所有竞争区域的处理；$J_S^{-1}$ 是缩放积分的结论，而非额外指定的加权规则。

在孤立点 $(z,1)$（$z\in Z_g$），导数秩为二，且 $$\det DF_g(z,1)=g'(z).$$ $F$ 侧强制性使该处有二维法向高斯积分，故证据为 $\varepsilon^2$ 阶；分支只有一个法向方向，证据为 $\varepsilon$ 阶。两者法向余维的差异正是选择机制：整个可数孤立族只有在其累积能抵消额外一个 $\varepsilon$ 因子时才可能保留，而高斯装填估计排除了这一可能。

::: remark
**注 3** (比较的是积分尺度而非点值). *不能通过比较两个零纤维点的能量来判断选择，因为它们的能量都为零。真正需要比较的是物理法向邻域上的积分：分支替换贡献一个 Jacobian 因子 $\varepsilon$，孤立单元贡献两个。下文还证明这些局部尺度可在整个非紧纤维上求和，不依赖隐含的重叠或枚举约定。*
:::

记 $$B_g:=\sum_{z\in Z_g}e^{-z^2/4}<\infty,\qquad
A_g:=(2\pi)^{-1/2}\int_\mathbb{R}\frac{e^{-s^2/2}}{\sqrt{1+g(s)^2}}\,ds.$$ 前者由几何引理导出，后者因被积函数严格为正而为正；它们分别记录可数全局几何与被选中分支的证据。

::: {#cor:quantitative-allocation-zh .corollary}
**推论 1** (归一化后的定量区域分配). *对充分小的 $\varepsilon$，存在仅依赖于 $g$ 的 $C_1,C_2,C_3>0$，使 $$Z_{g,\varepsilon}\ge C_1\varepsilon,\qquad
\mu_{g,\varepsilon}\!\left(\bigcup_{z\in Z_g}I_z\right)\le C_2\varepsilon,$$ 并且 $$\mu_{g,\varepsilon}\!\left(T^c\setminus\bigcup_{z\in Z_g}I_z\right)
\le C_3\varepsilon^{-1}e^{-e_\rho/(2\varepsilon^2)}.$$*
:::

::: proof
*证明。* 第一式由命题 [2](#prop:posterior-assembly-zh){reference-type="ref" reference="prop:posterior-assembly-zh"} 的正极限得到。根单元估计给出未归一化质量至多 $C_gB_g\varepsilon^2$，除以 $C_1\varepsilon$ 即得第二式；物理补集完全同理。此推论只记录后验层面的定量结论，并不参与前面的未归一化估计。 ◻
:::

# 证明与尖锐性

引理 [5](#lem:periodic-geometry-zh){reference-type="ref" reference="lem:periodic-geometry-zh"} 已从 $F$ 侧间距、一致强制性与显式间隙导出常数、高斯根和与真实区域分配；这里没有额外假设尾部控制或图册可和性。

::: proof
*引理 [2](#lem:sheet-scaling-zh){reference-type="ref" reference="lem:sheet-scaling-zh"} 的证明.* 在 $T=\{|y|\le1/2\}$ 内令 $x=s,y=\varepsilon u$。对任意有界连续函数 $\phi$， $$\varepsilon^{-1}\int_T\phi p_\varepsilon=
(2\pi)^{-1}\int_{|\varepsilon u|\le1/2}\phi(s,\varepsilon u)e^{-(s^{2}+\varepsilon^{2}u^{2})/2}
e^{-u^{2}[g(s)^{2}+(\varepsilon u-1)^{2}]/2}\,ds\,du.$$ 其由 $\|\phi\|_\infty e^{-s^{2}/2}e^{-u^{2}/8}$ 支配，故支配收敛给出 $$\varepsilon^{-1}\int_T\phi p_\varepsilon\to
(2\pi)^{-1/2}\int_\mathbb{R}\phi(s,0)
\frac{e^{-s^{2}/2}}{\sqrt{1+g(s)^{2}}}\,ds. \tag{1}$$ 这里移动积分域上的支配是统一的：在 $|\varepsilon u|\le1/2$ 时，$(\varepsilon u-1)^2\ge1/4$ 且 $e^{-\varepsilon^2u^2/2}\le1$；在域外将被积式定义为零。因此上述支配函数属于 $L^1(\mathbb{R}^2)$，(1) 是环境 Lebesgue 积分的收敛，而不是沿分支的形式积分。 ◻
:::

::: proof
*引理 [3](#lem:root-cells-zh){reference-type="ref" reference="lem:root-cells-zh"} 的证明.* 对 $I_z$ 写作 $(x,y)=(z+u,1+v)$，令 $a=(1-\rho)^{2}\min\{c^{2},1\}>0$。精确能量式和局部简单根界给出 $$|F_g(z+u,1+v)|^{2}\ge
a(u^{2}+v^{2}).$$ 再由 $(z+u)^{2}\ge z^{2}/2-u^{2}$。对任意 $\varepsilon>0$，存在与 $z,\varepsilon$ 无关的 $C_g$，使 $$\int_{I_z}p_\varepsilon\le C_g e^{-z^{2}/4}\varepsilon^{2}. \tag{2}$$ 事实上，因 $|u|,|v|\leq\rho$ 且 $(z+u)^{2}\geq z^{2}/2-u^{2}$，有 $$\int_{I_z}p_\varepsilon\leq (2\pi)^{-1}e^{-z^{2}/4}e^{\rho^{2}/2}
\int_{[-\rho,\rho]^{2}}e^{-a(u^{2}+v^{2})/(2\varepsilon^{2})}\,du\,dv
\leq \frac{e^{\rho^{2}/2}}{a}e^{-z^{2}/4}\varepsilon^{2}.$$ 故可取 $C_g=e^{\rho^{2}/2}/a$，它与 $z$ 和 $\varepsilon$ 无关。 引理已由装填估计导出 $\sum_{z\in Z_g}e^{-z^{2}/4}<\infty$，全部孤立分支证据为 $O(\varepsilon^{2})$。 ◻
:::

::: proof
*引理 [4](#lem:exterior-suppression-zh){reference-type="ref" reference="lem:exterior-suppression-zh"} 的证明.* 因 $T^{c}\subset S^{c}$，物理补集由引理中的能量间隙满足 $$\int_{T^{c}\setminus\bigcup_{z\in Z_g} I_z}p_\varepsilon\le
e^{-e_\rho/(2\varepsilon^{2})}=o(\varepsilon). \tag{3}$$ 乘有界函数时只需使用其上确界。 ◻
:::

::: proof
*命题 [2](#prop:posterior-assembly-zh){reference-type="ref" reference="prop:posterior-assembly-zh"} 及定理 [1](#thm:periodic-selection-zh){reference-type="ref" reference="thm:periodic-selection-zh"} 的证明.* 令 $\phi\equiv1$ 后，(1)--(3) 给出 $$\varepsilon^{-1}Z_{g,\varepsilon}\to(2\pi)^{-1/2}\int_\mathbb{R}
\frac{e^{-s^{2}/2}}{\sqrt{1+g(s)^{2}}}\,ds>0.$$ 将一般分子除以该正极限，即得弱收敛；在 Polish 空间 $\mathbb{R}^{2}$ 上，有界 Lipschitz 度量化弱收敛（同一组估计还给出一致紧性：截断 $|x|$ 并只保留有限个 $I_z$ 后，余集质量由高斯尾界或指数小的物理补集估计一致控制）。(2) 除以同一线性下界即得归一化孤立分支质量为 $O(\varepsilon)$。 更具体地，对任意 $\delta>0$，先截断分支积分中的 $|x|$ 使高斯尾部小于 $\delta$ 的固定倍数；再用高斯装填和的尾部仅保留有限个根单元。其余根单元证据为 $O(\varepsilon^2)$ 乘以可任意小的高斯级数尾部，除以正的线性证据下界后仍一致小；物理补集由 (3) 一致小。将有限分支段与有限根单元包含于一紧矩形，便得到一致紧性。这就证明命题，而其收敛和孤立质量结论正是主定理的结论。 ◻
:::

# 非紧装配：尾部、测试函数与常数 {#sec:assembly-details-zh}

这一节展开非紧性真正进入证明的两处。简单地说"使用拉普拉斯法后归一化"在这里不足够：既有无界的被选中分支，又有可数的未选中单元，二者需要不同的全局控制。

先看分支尾部。与分支管引理完全相同的缩放给出任意 $R>0$ 下 $$\begin{aligned}
\int_{T\cap\{|x|>R\}}p_\varepsilon
&\le (2\pi)^{-1}\varepsilon\int_{|s|>R}e^{-s^2/2}\,ds
\int_\mathbb{R}e^{-u^2/8}\,du\\
&=:C_S\varepsilon\int_{|s|>R}e^{-s^2/2}\,ds.
\end{aligned}$$ 这里把移动窗口外的重标度被积式延为零，并使用相同的法向支配函数。这是统一估计，而不是逐点收敛的推论；它说明连续分支的物理 $x$ 尾部完全由高斯先验控制。

再看根族尾部。令 $$B_g(N):=\sum_{\substack{z\in Z_g\\|z|>N}}e^{-z^2/4}.$$ 装填估计给出 $B_g(N)\downarrow0$，根单元估计给出 $$\int_{\bigcup_{\substack{z\in Z_g\\|z|>N}} I_z}p_\varepsilon\le C_gB_g(N)\varepsilon^2.$$ 前一估计是连续分支上的环境高斯尾部，后一估计则是离散可数族上的高斯加权装填；两者无法彼此代替。

::: {#prop:compact-containment-zh .proposition}
**命题 4** (显式紧集包含). *对任意 $\delta>0$，存在 $R,N<\infty$ 及 $\varepsilon_\delta>0$，使紧集 $$K_{R,N}:=([-R,R]\times[-1/2,1/2])\cup
\bigcup_{\substack{z\in Z_g\\|z|\le N}}\overline{I_z}$$ 满足 $$\mu_{g,\varepsilon}(K_{R,N})\ge1-\delta\qquad(0<\varepsilon\le\varepsilon_\delta).$$*
:::

::: proof
*证明。* 由 $\varepsilon^{-1}Z_{g,\varepsilon}$ 的正极限，缩小 $\varepsilon_\delta$ 后有 $$Z_{g,\varepsilon}\ge\tfrac12A_g\varepsilon\qquad(0<\varepsilon\le\varepsilon_\delta).$$ 先选 $R$，使前述分支尾界除以该线性下界后小于 $\delta/3$；再选 $N$，使 $2C_gB_g(N)/A_g<\delta/3$。一致分离使 $Z_g\cap[-N,N]$ 有限，故保留的根单元位于某一紧矩形内。根尾部估计除以线性下界小于 $\delta/3$，物理补集项再缩小 $\varepsilon_\delta$ 后也小于 $\delta/3$。这三部分覆盖 $K_{R,N}^{c}$。 ◻
:::

选择顺序很关键：$R,N$ 必须先由不依赖 $\varepsilon$ 的量选取，再取小噪声阈值；若反过来允许紧集依赖 $\varepsilon$，便不能推出紧性。对任意有界连续 $\phi$，将未归一化分子按分支管、根单元和物理补集分割。第一项由引理 [2](#lem:sheet-scaling-zh){reference-type="ref" reference="lem:sheet-scaling-zh"} 收敛，另外两项被 $\|\phi\|_\infty$ 乘以相应引理控制，故 $$\varepsilon^{-1}\int_{\mathbb{R}^2}\phi p_\varepsilon\longrightarrow
(2\pi)^{-1/2}\int_\mathbb{R}\phi(s,0)\frac{e^{-s^2/2}}{\sqrt{1+g(s)^2}}\,ds.$$ 令 $\phi\equiv1$ 即得到正的分母极限，取商便识别为 $\nu_g$。由于环境状态空间是 Polish 空间，对全体有界连续测试函数的收敛即为弱收敛，因而也是有界 Lipschitz 收敛。命题 [4](#prop:compact-containment-zh){reference-type="ref" reference="prop:compact-containment-zh"} 则提供了独立、定量的非紧尾部证书。

# 假设边界与失效方式 {#sec:assumption-boundaries-zh}

三个剖面函数条件分别排除了三种不同的局部论证无法全局化的方式。以下逐项说明它们各自承担的全局作用。第一，一致分离不仅是根标号方便：它使根集在物理空间中一致局部有限，并导出高斯装填和。若根在有界区间聚集，就不可能有共同半径的不交根单元；若根在无穷远增长过快，指定先验下的单元贡献也未必可和。

第二，一致局部强制性同样不可少。每个根简单只给出依根而变的线性下界，而证明需要全部单元共用的 $c$。若根越来越平坦，单元的有效宽度可能补偿名义上的余维二惩罚。逃逸残差虽保持整数零点的一致分离和逐点正则性，但斜率随根指标衰减，故归一化后验可沿适当噪声序列逃离每个紧集。

第三，外部间隙是残差条件而不是后验尾部条件：在移除实际选定的分支条带和根单元后，不得遗留低能通道。这才将补集变为指数小项。诸如"零集闭"一类弱条件不能阻止远离零纤维的非零残差趋于零，也不能排除局部纤维描述中看不到的竞争近极小值族。因此，本定理不是任意非紧或分层纤维、任意先验或任意维数的结论；它是对一个可直接验证并能导出实际区域分配和全局尾部的显式残差类的完整后验定理。

# 被选中系数的推导与可复用证明模式 {#sec:coefficient-template-zh}

单独写出极限系数的计算，既能核验常数，也能给相近的混合余维模型提供证明模板。分支管中精确的法向替换 $y=\varepsilon u$ 给出 $$|F_g(s,\varepsilon u)|^2=\varepsilon^2u^2\bigl(g(s)^2+(\varepsilon u-1)^2\bigr).$$ 固定 $s$ 后，法向能量趋于 $u^2(1+g(s)^2)$，于是 $$\int_\mathbb{R}e^{-u^2(1+g(s)^2)/2}\,du
=\frac{\sqrt{2\pi}}{\sqrt{1+g(s)^2}}.$$ 二维先验贡献 $(2\pi)^{-1}$，故 (1) 中的系数为 $$\frac{(2\pi)^{-1/2}}{\sqrt{1+g(s)^2}}.$$ 其常数因子在后验归一化时抵消，留下 $q_g/Q_g$。几何上，这正是沿分支的先验乘以法向高斯质量再除以 Jacobian $J_S(s)$；但直接缩放证明仍不可省，因为它在非紧环境后验中验证了该解释、固定了常数并给出关于 $s$ 一致的支配。

对含多个候选分支的残差，证明可按下列顺序复用：

1.  给出被选中管、竞争单元和补集构成的实际物理分割；

2.  在被选中分支上计算法向缩放与可积支配；

3.  对每个竞争单元得到统一法向下界并导出先验加权可和界；

4.  在补集上证明正能量间隙；

5.  在除以实际共同归一化常数前比较所有证据阶数。

本定理逐项实现上述五步，且没有引入单独的图册测度。尤其，可数求和只在物理根单元固定之后才出现，其求和项由先验及根中心坐标估计决定。

这个顺序避免两个常见但无效的捷径。第一，逐层计算局部余面积系数后直接对无穷分支相加，不能给出可和性或紧性。第二，在验证其他物理区域可忽略前先归一化某个被选中分支，得到的可能只是替代条件律，而不是环境后验的极限。上一节的分支尾部、根尾部和物理补集估计说明，只有在全局控制建立后这些直觉才成立。高维情形中，余维 $k$ 的被选中分支通常贡献 $\varepsilon^k$；但这只是证明指导而非本文声称的一般定理，本文只对该平面残差给出完整论证。

# 尖锐机制的细节 {#sec:sharpness-details-zh}

逃逸例用于区分主定理的全局假设与"每个根局部正则"这一较弱陈述。对 $$H(x)=e^{-x^2/2}\sin(\pi x)$$ 在整数根 $n$ 处，有 $|H'(n)|=\pi e^{-n^2/2}$，故一维高斯先验下的局部拉普拉斯系数为 $$\frac{(2\pi)^{-1/2}e^{-n^2/2}}{|H'(n)|}=\frac{(2\pi)^{-1/2}}{\pi},$$ 完全不随 $|n|$ 衰减。这揭示逃逸机制：先验惩罚远处根，但根处越来越小的局部斜率在局部证据尺度上恰好抵消该惩罚。

对 $\varepsilon_N=e^{-N^2/2}/N^2$，当 $1\le n\le N$ 时，窗口半径 $\varepsilon_N/|H'(n)|$ 至多为 $N^{-2}$ 的常数倍，因此可取互不相交窗口。Taylor 定理使窗口内 $|H|$ 保持噪声阶，而先验的相对变化由 $n\varepsilon_N/|H'(n)|\le(\pi N)^{-1}$ 一致控制。因此 $N$ 个窗口各自给未归一化证据贡献 $\varepsilon_N$ 的共同常数倍；任何固定紧集仅相交有限个根邻域，证据至多为 $C_K\varepsilon_N$。归一化后，紧集质量为 $O(N^{-1})$。

这不是一个形式级数的失败，而是实际归一化有限噪声后验的失败。该例保持根的一致分离，却因振幅 $e^{-x^2/2}$ 衰减而无法同时保留共同局部强制性和正外部残差间隙。故它不是主定理的反例，而是说明仅凭局部正则性加分离不足以推出全局后验紧性。

::: {#prop:escaping-sharpness-zh .proposition}
**命题 5** (局部正则性不能推出后验紧性). *令 $H(x)=e^{-x^{2}/2}\sin(\pi x)$，并对 $N\ge1$ 令 $\varepsilon_N=e^{-N^{2}/2}/N^{2}$。对 $\varepsilon>0$ 记 $$Z^H_\varepsilon:=\int_\mathbb{R}(2\pi)^{-1/2}e^{-x^{2}/2}
 e^{-H(x)^{2}/(2\varepsilon^{2})}\,dx.$$ 对任意可测集 $A$，定义 $$\mu_N^H(A):=(Z^H_{\varepsilon_N})^{-1}
 \int_A(2\pi)^{-1/2}e^{-x^{2}/2}
 e^{-H(x)^{2}/(2\varepsilon_N^{2})}\,dx.$$ 则 $\mu_N^H$ 为残差 $H$、噪声 $\varepsilon_N$ 所对应的真实归一化高斯后验。函数 $H$ 光滑、每个 $n\in\mathbb Z$ 都是正则零点，且任意紧集 $K\subset\mathbb{R}$ 满足 $$\lim_{N\to\infty}\mu_N^{H}(K)=0.$$ 从而 $\{\mu_N^{H}:N\ge1\}$ 不紧，并且不可能沿 $N\to\infty$ 有有界 Lipschitz 概率律极限。*
:::

::: proof
*证明。* $H'(n)=\pi(-1)^{n} e^{-n^{2}/2}\ne0$，并且局部高斯系数恒为 $(2\pi)^{-1/2}/\pi$。对 $1\le n\le N$ 取不交窗口区间 $[n-a\varepsilon_N/|H'(n)|,n+a\varepsilon_N/|H'(n)|]$，其中 $a>0$ 足够小。泰勒估计和先验的有界相对变化给出每个窗口对未归一化证据的贡献至少为 $c\varepsilon_N$，故 $Z^H_{\varepsilon_N}\ge cN\varepsilon_N$。另一方面，任意固定紧集可由有限个最近整数单元覆盖，且每个单元上 $H$ 有正的局部斜率，故其未归一化质量至多 $C_K\varepsilon_N$。于是 $\mu_N^{H}(K)\le C_K/(cN)\to0$。Lean 补充材料使用与此归一化后验等价的 $N(0,\varepsilon_N^{2})$ 似然函数：因此它验证同一归一化后验及其非紧性，而未归一化的窗口/证据界与此处仅相差一个共同的、依赖 $\varepsilon_N$ 的正因子。该例不属于一致分离剖面函数类，因此它是主定理的尖锐性边界，而非反例。 ◻
:::

# 与已有工作的关系及形式化验证

补充材料收录了 Lean 4 对辅助校准（包括变雅可比示例和径向复杂度对）的形式化；它们不用于定理 [1](#thm:periodic-selection-zh){reference-type="ref" reference="thm:periodic-selection-zh"} 的证明。

本文的贡献是在无周期性假设的一致分离剖面函数类上，给出混合法向余维情形的完整高斯后验选择定理。Stuart 给出贝叶斯逆问题基线 [Stuart, 2010]；Léger--Vialard 给出正则几何拉普拉斯基线 [Léger--Vialard, 2023]；Minea--Păltănea 说明可数极值点必须做真实尾部分析 [Minea--Păltănea, 2015]。近期的残差后验工作处理唯一光滑图与非奇异状态 Jacobian 下的行列式校正极限 [Cottom--Olsson, 2026]；CoCoS 处理正则满行秩的余面积/Fixman 极限 [Xu et al., 2026]；manifold lifting 处理正则约束后验几何 [Au--Graham--Thiery, 2023]；Ievlev 的分层理论则采用紧致有限分层和预先给定的适配法向单元分解 [Ievlev, 2026]。

与这些正则、唯一图或紧致有限框架不同，定理 [1](#thm:periodic-selection-zh){reference-type="ref" reference="thm:periodic-selection-zh"} 处理的纤维同时具有非紧分支、可数竞争分支与两种法向余维。具体地，Ievlev 的紧基底无法容纳本文的非紧分支；Cottom--Olsson 的唯一光滑图假设也因本纤维的混合法向余维而失效。实际区域分配、高斯尾部控制与外部间隙均从可验证的 $F$ 侧间距与残差几何导出。本结果针对这一明确、无周期性的模型类建立；并不将其表述为任意非紧分层后验的定理。

# 解析定位与可迁移边界 {#sec:analytic-position-zh}

本结果位于三类分析工作的交汇处，但任何单独一类都不能推出主定理。贝叶斯逆问题理论提供有限噪声后验及其小噪声行为的问题框架 [Stuart, 2010]；几何拉普拉斯与余面积计算解释正则分支上的局部法向 Jacobian 因子 [Léger--Vialard, 2023; Au--Graham--Thiery, 2023]；可数极值点研究则说明无穷局部贡献需要独立的全局尾部论证 [Minea--Păltănea, 2015]。本文同时需要三者：被选中分支非紧，而竞争分支可数且法向余维不同。

对紧正则约束流形，紧性常常给出有限图册与统一法向邻域，局部余面积系数可以由有限图拼接。这里分支非紧且另一部分有无穷多个物理单元，紧性无法自动给出根单元求和或概率律尾部。标准高斯先验也并非装饰：它既控制连续分支的 $x$ 尾部，又给离散装填估计提供导出的权重。

本定理也不同于唯一约束解图的结论。唯一图只有一种局部法向结构，而 $F_g^{-1}(0)$ 同时含分支和孤立点，不能用一个固定秩 Jacobian 行列式统一处理。必须比较其法向高斯积分在证据尺度上的相对阶数，才能得到选择律，而不仅是未归一化局部系数。

对新残差，可复用的是证明结构而非一个抽象自动定理：需要精确的被选中管缩放与可积支配、竞争单元的统一法向下界及先验加权可和性、补集的字面低能排除，以及共同归一化前的证据尺度比较。如何验证这四项是模型相关的，不能以"根正则"或"已命名图册"替代。

## 后验是环境概率律

极限测度 $\nu_g$ 支持在一维集合上，而每个 $\mu_{g,\varepsilon}$ 都是 $\mathbb{R}^2$ 上绝对连续的概率测度。因此这里并非固定参考测度下密度相等，而是环境概率测度的弱收敛。引理 [2](#lem:sheet-scaling-zh){reference-type="ref" reference="lem:sheet-scaling-zh"} 在积分前保留 $\phi(s,\varepsilon u)$ 中的环境法向变量；只有积分和归一化后，极限才成为支持在分支上的测度。

这一区分还排除两种歧义：符号上重新分配分支标签若不改变实际环境积分便无意义；未归一化渐近系数本身也不是后验主张，必须在相同噪声尺度上控制竞争证据与分母。显式使用 $Z_{g,\varepsilon}$ 及紧集包含命题，正是为在定理内而非靠非正式拉普拉斯术语解决这两点。

Lean 开发与上文解析证明逐项对齐，但不扩大其实际覆盖边界：

::: description
P1 的一致分离剖面模块验证字面零纤维与能量恒等式、共同物理几何、孤立单元的局部强制性以及残差侧外部间隙；这些正是引理 [5](#lem:periodic-geometry-zh){reference-type="ref" reference="lem:periodic-geometry-zh"} 的几何输入。

P2 的一致分离缩放模块验证精确法向缩放恒等式及其与剖面无关的指数下界；P2 的周期分支律模块进一步在周期可容许子类上形式化支配收敛下的分支积分和环境可观测量极限。引理 [2](#lem:sheet-scaling-zh){reference-type="ref" reference="lem:sheet-scaling-zh"} 中无周期性的支配收敛步骤仍由本文给出解析证明。

根装填级数、其统一高斯积分以及将字面间隙转化为积分估计（引理 [3](#lem:root-cells-zh){reference-type="ref" reference="lem:root-cells-zh"}--[4](#lem:exterior-suppression-zh){reference-type="ref" reference="lem:exterior-suppression-zh"}）均是正文解析部分；Lean 提供其几何输入，并未把它们宣称为可数图册定理。

命题 [2](#prop:posterior-assembly-zh){reference-type="ref" reference="prop:posterior-assembly-zh"} 的归一化、一致紧性及有界 Lipschitz 收敛，均由四个显示估计在正文中解析推出；没有以 Lean 定理代替这一装配论证。

`P3PeriodicProfileSharpness.lean` 形式化真实归一化逃逸后验及其非紧性。
:::

因此，形式化文件核验证确的代数及特定测度论组成部分；本文独立给出非紧可数族估计和概率律装配。精确命令、模块---主张对应与可信边界检查见 `REPRODUCIBILITY.md`。


## 参考文献

1. A. M. Stuart, *Inverse problems: a Bayesian perspective*, Acta Numerica **19** (2010), 451--559. <https://doi.org/10.1017/S0962492910000061>

2. F. Léger and F.-X. Vialard, *A geometric Laplace method*, Pure and Applied Analysis **5** (2023), no. 4, 1041--1080. <https://doi.org/10.2140/paa.2023.5.1041>

3. B. Minea and E. Păltănea, *Laplace's method for the case of a countably infinite set of global maximum points*, Bulletin mathématique de la Société des Sciences Mathématiques de Roumanie **58(106)** (2015), no. 1, 81--94. <https://rms.unibuc.ro/bulletin/volumes/58-1/node8.html>

4. P. Ievlev, *Laplace Asymptotics near Stratified Minimum Sets*, arXiv:2608.02626 (2026). <https://arxiv.org/abs/2608.02626>

5. K. X. Au, M. M. Graham, and A. H. Thiery, *Manifold lifting: scaling Markov chain Monte Carlo to the vanishing noise regime*, Journal of the Royal Statistical Society Series B **85** (2023), 757--784. <https://doi.org/10.1093/jrsssb/qkad023>

6. J. Xu, D. Zeng, J. Paisley, and Q. Zhao, *The right measure for physics-constrained generation: a co-area correction for posterior-consistent PDE inverse problems*, arXiv:2606.04804 (2026). <https://arxiv.org/abs/2606.04804>

7. J. Cottom and E. Olsson, *Constraint residuals, graph posteriors, and determinant-corrected full-space targets in Bayesian inverse problems*, arXiv:2606.09594 (2026). <https://arxiv.org/abs/2606.09594>

8. M. Dashti and A. M. Stuart, *The Bayesian approach to inverse problems*, in R. Ghanem, D. Higdon, and H. Owhadi (eds.), *Handbook of Uncertainty Quantification*, Springer, 2017. <https://arxiv.org/abs/1302.6989>

9. C. Schillings, B. Sprungk, and P. Wacker, *On the convergence of the Laplace approximation and noise-level-robustness of Laplace-based Monte Carlo methods for Bayesian inverse problems*, Numerische Mathematik **145** (2020), 915--971. <https://doi.org/10.1007/s00211-020-01131-1>

10. T. Helin and R. Kretschmann, *Non-asymptotic error estimates for the Laplace approximation in Bayesian inverse problems*, Numerische Mathematik **150** (2022), 521--549. <https://doi.org/10.1007/s00211-021-01266-9>

11. T. Bui-Thanh, O. Ghattas, J. Martin, and G. Stadler, *A computational framework for infinite-dimensional Bayesian inverse problems. Part I: The linearized case, with application to global seismic inversion*, SIAM Journal on Scientific Computing **35** (2013), no. 6, A2494--A2523. <https://doi.org/10.1137/12089586X>

12. S. L. Cotter, G. O. Roberts, A. M. Stuart, and D. White, *MCMC methods for functions: modifying old algorithms to make them faster*, Statistical Science **28** (2013), no. 3, 424--446. <https://doi.org/10.1214/13-STS421>

13. M. Hairer, A. M. Stuart, and S. J. Vollmer, *Spectral gaps for a Metropolis-Hastings algorithm in infinite dimensions*, Annals of Applied Probability **24** (2014), no. 6, 2455--2490. <https://doi.org/10.1214/13-AAP982>

14. T. Cui, K. J. H. Law, and Y. M. Marzouk, *Dimension-independent likelihood-informed MCMC*, Journal of Computational Physics **304** (2016), 109--137. <https://doi.org/10.1016/j.jcp.2015.10.008>

15. A. Beskos, M. Girolami, S. Lan, P. E. Farrell, and A. M. Stuart, *Geometric MCMC for infinite-dimensional inverse problems*, Journal of Computational Physics **335** (2017), 327--351. <https://doi.org/10.1016/j.jcp.2016.12.041>

16. P. Diaconis, S. Holmes, and M. Shahshahani, *Sampling from a manifold*, in *Advances in Modern Statistical Theory and Applications: A Festschrift in Honor of Morris L. Eaton*, IMS Collections **10** (2013), 102--125. <https://doi.org/10.1214/12-IMSCOLL1006>

17. M. Brubaker, M. Salzmann, and R. Urtasun, *A family of MCMC methods on implicitly defined manifolds*, Proceedings of AISTATS 2012, PMLR **22** (2012), 161--172. <https://proceedings.mlr.press/v22/brubaker12.html>

18. H. Federer, *Curvature measures*, Transactions of the American Mathematical Society **93** (1959), no. 3, 418--491. <https://doi.org/10.1090/S0002-9947-1959-0110078-1>

19. L. Simon, *Lectures on Geometric Measure Theory*, Proceedings of the Centre for Mathematical Analysis, Australian National University, vol. 3, 1983. <https://projecteuclid.org/proceedings/pcma/1416406261>

20. L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, CRC Press, 1992; revised edition, 2015. <https://doi.org/10.1201/b18333>

21. P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces: Fractals and Rectifiability*, Cambridge University Press, 1995. <https://www.cambridge.org/core/books/geometry-of-sets-and-measures-in-euclidean-spaces/3E3DDE579ABAEEC863B8964D68DCC72F>

22. R. Bott, *Nondegenerate critical manifolds*, Annals of Mathematics **60** (1954), no. 2, 248--261. <https://www.jstor.org/stable/1969631>

23. S. Watanabe, *Algebraic Geometry and Statistical Learning Theory*, Cambridge University Press, 2009. <https://doi.org/10.1017/CBO9780511800474>

24. L. de Moura, S. Kong, J. Avigad, F. van Doorn, and J. von Raumer, *The Lean theorem prover (system description)*, in *Automated Deduction--CADE-25*, Lecture Notes in Computer Science **9195**, Springer, 2015, 378--388. <https://doi.org/10.1007/978-3-319-21401-6_26>

25. The mathlib Community, *The Lean mathematical library*, Proceedings of the 9th ACM SIGPLAN International Conference on Certified Programs and Proofs (CPP 2020), 367--381. <https://doi.org/10.1145/3372885.3373824>
