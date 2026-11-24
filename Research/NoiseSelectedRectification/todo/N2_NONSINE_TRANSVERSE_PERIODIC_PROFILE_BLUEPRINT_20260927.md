# 非 sine 横向非退化周期 profile：独立原子与缺口

选取 \(g(t)=\sin(\pi t)+\sin^3(\pi t)\)。这不是 sine 的常数倍；整数格零点不变，\(g'(n)=(-1)^n\pi\)，且 \(|g(t)|\ge|\sin(\pi t)|\)。在周期混合余维模型的孤立根 \((n,1)\) 附近，将原残差第一分量的 sine 替换为 \(g\)。缩放坐标 \((x,y)=(n+\varepsilon u,1+\varepsilon v)\) 的新核在 \(\varepsilon\downarrow0\) 时逐点收敛至原核；新似然不大于 sine 似然。

[`N2PeriodicPerturbedProfileIsolatedAtoms20260927.lean`](../N2PeriodicPerturbedProfileIsolatedAtoms20260927.lean) 已形式化并通过 `lake env lean`：新核的逐点极限、同一个可积 Gaussian 逐格主控、每格积分极限、新模型归一化孤立格质量与旧模型相同的严格正系数，以及统一可求和主控下所有格质量之和的极限。两个主要极限定理的 `#print axioms` 仅列 Lean 标准的 `propext`、`Classical.choice`、`Quot.sound`。

[`N2PeriodicPerturbedPhysicalEvidence20260927.lean`](../N2PeriodicPerturbedPhysicalEvidence20260927.lean) 进一步定义**实际物理 residual** \(F_g(x,y)=(y g(x),y(y-1))\) 与其 Gaussian density；形式化其零纤维恰为原非紧 sheet 与全部整数格孤立根，证明新能量逐点不小于旧能量，所以原 physical atlas 的 cemetery 指数界转移；并用真实 Jacobian 换元严格证明每格积分等于 \(\varepsilon^2\) 乘新核积分。可数互斥孤立格装配后，**实际归一化 Gaussian 孤立区域质量**除以 \(\varepsilon^2\) 收敛于原模型相同的严格正系数 \(A\)。cemetery 质量除以 \(\varepsilon^2\) 也趋零。

[`N2PeriodicPerturbedSheetSecondOrder20260927.lean`](../N2PeriodicPerturbedSheetSecondOrder20260927.lean) 证明新 sheet 核等于旧核乘一个与 \(\varepsilon\) 无关、落在 \([0,1]\) 的因子。旧差商的可积主控因此保留；新一阶变分对法向坐标为奇函数，其积分为零。经实际物理 sheet 换元，sheet 质量等于 \(L_g\varepsilon+o(\varepsilon^2)\)，其中
\[
L_g=C\int_{\mathbb R^2}e^{-s^2/2}e^{-u^2(1+g(s)^2)/2}\,ds\,du>0,
\qquad C=(2\pi)^{-1}.
\]

[`N2PeriodicPerturbedFullEvidenceSecondOrder20260927.lean`](../N2PeriodicPerturbedFullEvidenceSecondOrder20260927.lean) 将实际 sheet、可数孤立格与 cemetery 三块积分精确相加，证明**完整 Gaussian evidence**
\[
E_g(\varepsilon)=L_g\varepsilon+A\varepsilon^2+o(\varepsilon^2),\qquad L_g>0,\quad A>0,
\]
其中 \(A\) 为原 sine 模型的显式可求和孤立根系数。定向 `lake build` 成功（8,799 jobs）；最终极限定理的 `#print axioms` 仅列 Lean 标准公理。这个结论是第二个实际非线性周期模型的全 evidence 结果；它仍不足以单独宣称一般 profile 类定理或历史首创，优先权和论文定位须另行核验。
