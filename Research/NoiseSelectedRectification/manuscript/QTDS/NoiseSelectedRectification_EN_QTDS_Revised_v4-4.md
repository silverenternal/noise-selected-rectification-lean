# Global Preimage Selection on Noncompact Fibres of Skew-Product Maps

**YuGuo Li**  
China Jiliang University, 258 Xueyuan St, Xiasha Higher Education Park, China  
ORCID: <https://orcid.org/0009-0000-5206-9403>
> **ARCHIVED INTERNAL DRAFT — NOT FOR UPLOAD.** The canonical submission source is
> `../en/main.tex`; this historical Markdown rendering is retained only for
> revision provenance and is not synchronized with the final theorem set.
> QTDS editorial review draft. `../en/main.tex` is the submission source;
> synchronize prose into that source only within the scope recorded in
> `QTDS_SUBMISSION_SCOPE.md`. This v4-4 snapshot retains superseded
> preprint-inclusive comparison prose; do not treat it as an independently
> submit-ready source or use it to overwrite `../en/main.tex`.

## Abstract

We study global component selection in the one-step preimage of a fixed point for the two-dimensional skew-product map $$F_g(x,y)=\bigl(y g(x),y(y-1)\bigr),$$ where $g$ is a $C^{3}$ function whose zero set is uniformly separated, has uniform local coercivity near its zeros, and has a positive residual gap outside fixed neighbourhoods of the zeros; no periodicity hypothesis is imposed. The fibre $F_g^{-1}(0,0)$ combines a noncompact codimension-one branch with a countable family of codimension-two preimages. We use a normalized small-noise Gaussian residual measure to quantify selection among these competing components. The main theorem identifies the limiting ambient-space probability measure: the noncompact branch is globally selected and has density proportional to $e^{-x^{2}/2}/\sqrt{1+g(x)^{2}}$ there, while the isolated preimages contribute only $O(\varepsilon)$ after normalization. The proof derives a physical allocation of the fibre, a Gaussian packing bound for the root family, and an explicit low-energy complement estimate directly from the profile conditions. A smooth escaping example shows that local regularity alone cannot prevent loss of global tightness.


**Keywords:**\
skew-product dynamical systems; noncompact preimage fibres; global preimage selection; small-noise asymptotics; mixed codimension; weak convergence.

**2020 Mathematics Subject Classification:** 37C05; 60B10; 41A60.

# Introduction

We consider the skew-product discrete dynamical system $$F_g(x,y)=\bigl(y g(x),y(y-1)\bigr).$$ Rather than studying forward asymptotic dynamics, we investigate a global inverse-geometric question: how a vanishing perturbation selects among components of the one-step preimage of the fixed point $(0,0)$. The second coordinate evolves independently as $y_{n+1}=y_n(y_n-1)$; it has the fixed point $y=0$ and the preimage $y=1$. Consequently, the fibre $F_g^{-1}(0,0)$ contains a noncompact branch at $y=0$ and a root-indexed family at $y=1$.

This problem is global because the fibre contains infinitely many locally regular pieces of different normal codimensions. A local normal calculation does not by itself determine the contribution of the entire noncompact fibre, the summability of the isolated preimages, or the tightness of a normalized small-noise law. We use a Gaussian residual measure as the perturbative selection mechanism; in Bayesian inverse-problem terminology, it is the likelihood-weighted law associated with the residual [Stuart, 2010]. Geometric Laplace expansions provide a local benchmark [Léger--Vialard, 2023], but the main issue here is the global assembly of all physical components.

We isolate a nonlinear family in which this global preimage-selection question has a checkable sharp answer. The factor $y(y-1)$ creates both a noncompact branch $y=0$ and a root-indexed isolated branch $y=1$. Figure 1 records the exact geometry for the concrete nonperiodic profile introduced in Proposition 2; it is included for orientation, not as numerical evidence. Let $g:\mathbb{R}\to\mathbb{R}$ be $C^{3}$, let $Z_g=g^{-1}(0)$ be nonempty, and, for $x\in\mathbb{R}$, write $\operatorname{dist}(x,Z_g):=\inf_{r\in Z_g}|x-r|$. Suppose that there are $d,c,\rho,\eta>0$ with $\rho<d/4$ and $\rho\leq1/4$, such that $$\begin{aligned}
 |r-s|&\ge d &&(r,s\in Z_g,\ r\ne s),\\
 |g(r+u)|&\ge c|u| &&(r\in Z_g,\ |u|\le\rho),\\
 \operatorname{dist}(x,Z_g)&\ge\rho\quad\Longrightarrow\quad |g(x)|\ge\eta
 &&(x\in\mathbb{R}).
\end{aligned}$$ These are F-side hypotheses: they mention neither a chart atlas nor a measure estimate. The map $F_g$ has the exact one-step preimage fibre

$$F_g^{-1}(0,0)=\{(x,0):x\in\mathbb{R}\}\ \cup\ \{(z,1):z\in Z_g\}.$$

These objects are used throughout the proof.

<figure id="fig:fibre-selection">
  <img src="figures/fibre_selection.svg" alt="One-step preimage fibre with its selected noncompact branch and isolated competing preimages." />
  <figcaption><strong>Figure 1.</strong> An explicit nonperiodic profile and its one-step preimage geometry. (a) The admissible profile $g_a(x)=(1+\tfrac14\tanh x)\sin x$ has $Z_{g_a}=\pi\mathbb Z$ but is not periodic, because its positive and negative tails have different amplitudes. (b) Contours of the exact energy $|F_{g_a}(x,y)|^2$, together with $F_{g_a}^{-1}(0,0)$: the heavy line is the noncompact branch $S=\mathbb{R}\times\{0\}$, the dots are isolated preimages $(z,1)$, and the dashed rectangles are representative disjoint root cells $I_z$. The shaded strip is $T=\{|y|\le1/2\}$. The plot records the model-specific geometry; the global selection conclusion follows from the normal-direction rescaling and noncompact-assembly estimates below.</figcaption>
</figure>

Thus a codimension-one preimage branch competes with countably many codimension-two preimages. The standard Gaussian prior makes this a genuinely noncompact problem. The class is strictly broader than the periodic-function special case: a periodic profile with a nonempty finite set of regular roots per period satisfies these hypotheses, while neither the locations of the roots nor the profile need repeat here.

Our result is not a theorem for arbitrary noncompact preimage fibres, nor is it a single-profile calculation. It is a theorem for a periodicity-free, uniformly controlled class. Every global estimate is traceable to uniform root separation, explicit residual coercivity, and Gaussian decay. Exact algebraic identities used below are recorded in the supplementary material; the global packing, integration, and probability-law arguments are established in the text.

# Skew-product structure and preimage geometry {#sec:dynamical-formulation}

The map can be viewed as a skew product over the one-dimensional base map
\[
 p(y)=y(y-1),
\]
with the first coordinate providing the profile-dependent fibre dynamics. This is the standard base--fibre viewpoint for discrete dynamics and forced systems; see Katok--Hasselblatt [Katok--Hasselblatt, 1995] and Stark [Stark, 1997] for background settings. The base fixed point $y=0$ has the one-step preimages $0$ and $1$. The factor $y$ in the first coordinate then gives the exact decomposition
\[
 F_g^{-1}(0,0)=S\cup P_g,
 \qquad
 S=\mathbb{R}\times\{0\},
 \qquad
 P_g=\{(z,1):z\in Z_g\}.
\]
Thus the relevant dynamical object is not an invariant set obtained from forward iteration, but the geometry of the preimage of a fixed point. The perturbative question is whether the small-noise selection mechanism chooses one component of this preimage over the others after the ambient normalization is performed.

The paper's scope is organized around this geometry:

1. it identifies a periodicity-free class of skew-product maps whose fixed-point preimage has one noncompact branch and a countable isolated branch;
2. it gives explicit profile conditions that make the global preimage decomposition physically usable, including uniform cell separation and an exterior residual gap;
3. it proves that the noncompact branch is selected at the evidence scale, while the isolated branch loses one power of the noise parameter after normalization;
4. it shows by an escaping example why local regularity of individual preimages does not imply global selection or tightness.

The Gaussian residual measure is used only to quantify this component selection. The theorem therefore concerns a perturbative inverse geometry associated with a discrete dynamical system; it does not claim a result about entropy, invariant measures, attractors, Lyapunov exponents, or the asymptotic behaviour of forward orbits.

The paper is organized accordingly. Sections [3](#sec:profiles)–[4](#sec:examples) state and test the profile hypotheses; Section [5](#sec:theorem) gives the selection law; Sections [6](#sec:geometry)–[9](#sec:assembly-details) assemble its global proof; and the final sections delimit assumption boundaries, relation to adjacent work, and scope.

Section [2](#sec:dynamical-formulation) records the skew-product structure and the preimage decomposition; Section [14](#sec:analytic-position) discusses the dynamical-systems content and the limits of the transfer argument.

# Verifiable profile hypotheses and their role {#sec:profiles}

The hypotheses are imposed on the residual itself, rather than on a chosen atlas or on a prospective limiting law. They have three distinct roles. Separation bounds the number of roots per unit interval and hence controls the Gaussian root sum. Uniform simplicity provides a common quadratic normal-energy bound in every isolated cell. The exterior gap rules out mass away from the sheet and the selected root cells at an exponential small-noise scale. None of these three conclusions is assumed separately.

::: {#lem:periodic-admissible .lemma}
**Lemma 1** (Periodic profiles are admissible). *Let $g\in C^{3}(\mathbb{R})$ be $L$-periodic. If $g$ has a finite nonempty set of zeros in $[0,L)$ and every such zero is simple, then $g$ satisfies the three F-side hypotheses for some $d,c,\rho,\eta>0$.*
:::

::: proof
*Proof.* Distinct zeros in one period have a positive minimum separation; periodicity extends this to all of $Z_g$, yielding $d>0$. Since $g'$ is nonzero at each of finitely many zeros, continuity gives a common neighbourhood radius and a common lower bound $|g(r+u)|\ge c|u|$. Choose $\rho$ smaller than this radius and than $d/4$. The complement in $[0,L]$ of the $\rho$-neighbourhoods of the finitely many zeros is compact and contains no zero of $g$. The positive minimum of $|g|$ there is an admissible $\eta$, and periodicity extends the same gap to the real line. ◻
:::

::: remark
**Remark 1** (Why periodicity is absent from the theorem). *The preceding lemma is only a convenient verification device. The proof below uses neither a period nor a fundamental domain: it uses only the three displayed F-side conditions. Thus any nonperiodic profile for which those literal conditions can be checked belongs to the same theorem class.*
:::

# Concrete nonperiodic profiles and the scope of the hypotheses {#sec:examples}

The periodic verification lemma is useful, but it does not describe the whole class in the theorem. The following elementary family makes the periodicity-free content explicit and also records why the three F-side conditions are natural global hypotheses rather than notation for a local implicit-function argument.

::: {#prop:aperiodic-family .proposition}
**Proposition 2** (A nonperiodic admissible family). *Let $a\in C^3(\mathbb{R})$ satisfy $0<m\leq a(x)\leq M<\infty$ for every $x$, and set $$g_a(x)=a(x)\sin x.$$ Then $g_a$ satisfies the F-side hypotheses. In particular, $$a(x)=1+\tfrac14\tanh x$$ produces an admissible nonperiodic profile.*
:::

::: proof
*Proof.* The zero set is $Z_{g_a}=\pi\mathbb Z$, hence it is separated by $d=\pi$. Choose $0<\rho<\min\{\pi/4,1/4\}$. For $r\in\pi\mathbb Z$ and $|u|\leq\rho$, the elementary inequality $|\sin u|\geq(2/\pi)|u|$ gives $$|g_a(r+u)|=a(r+u)|\sin(r+u)|
 \geq \frac{2m}{\pi}|u|.$$ If $\operatorname{dist}(x,\pi\mathbb Z)\geq\rho$, periodicity of the sine factor gives $|\sin x|\geq\sin\rho$, and hence $$|g_a(x)|\geq m\sin\rho.$$ Thus $c=2m/\pi$ and $\eta=m\sin\rho$ work. The displayed choice of $a$ is smooth, bounded above and below by positive constants, and is not periodic because it has distinct limits at $-\infty$ and $+\infty$. ◻
:::

This example is deliberately simple. It shows that periodic root placement is not needed, and it isolates the genuinely relevant information: one physical radius which works at every root, plus a residual gap away from all of those root neighbourhoods. Neither condition follows from the statement that each root is individually regular. For example, a sequence of regular roots can have slopes tending to zero, leaving no shared coercivity constant; the escaping example in Section [12](#sec:sharpness){reference-type="ref" reference="sec:sharpness"} exhibits exactly this phenomenon. Likewise, a nonzero residual may become arbitrarily small far from its zero set, so a local chart calculation does not by itself control the normalized measure mass in the physical complement.

There are two useful ways to read the theorem class. First, it is a class of residuals: its assumptions can be verified before any normalized measure is formed, and do not contain a summable atlas weight, an enumeration of roots, or a tightness conclusion. Second, it is a class of noncompact fibres with one globally selected codimension-one component and a countable set of competing codimension-two components. The proof uses the standard Gaussian prior to derive a summable weight for the latter components. Replacing the prior by a different tail profile would require rechecking that derived summability step; it is not hidden in the definition of an admissible profile.

# Small-noise selection measure and main theorem {#sec:theorem}

Let $\varphi_2(x,y)=(2\pi)^{-1}\exp[-(x^{2}+y^{2})/2]$. For $\varepsilon>0$, define the normalized small-noise Gaussian residual measure (equivalently, the induced posterior measure) $$\mu_{g,\varepsilon}(A)=\frac{1}{Z_{g,\varepsilon}}
 \int_A \varphi_2(z)\exp\!\left[-\frac{|F_g(z)|^{2}}{2\varepsilon^{2}}\right]dz,
 \qquad
 Z_{g,\varepsilon}=\int_{\mathbb{R}^{2}}\varphi_2(z)e^{-|F_g(z)|^{2}/(2\varepsilon^{2})}dz.$$ No branch label or surrogate measure occurs in this definition.

Set $$q_g(x)=\frac{e^{-x^{2}/2}}{\sqrt{1+g(x)^{2}}},\qquad
 Q_g=\int_\mathbb{R}q_g(x)\,dx,$$ and define $\nu_g$ by $$\int\phi\,d\nu_g=Q_g^{-1}\int_\mathbb{R}\phi(x,0)q_g(x)\,dx.$$ The integral is finite and positive because $0<(1+g^{2})^{-1/2}\leq1$.

Let $\rho$ be the common physical radius in the hypotheses and write $I_z=(z-\rho,z+\rho)\times(1-\rho,1+\rho)$ for $z\in Z_g$. Write throughout $$p_\varepsilon(z)=\varphi_2(z)\exp[-|F_g(z)|^2/(2\varepsilon^2)].$$

::: {#thm:preimage-selection .theorem}
**Theorem 1** (Global selection of the noncompact preimage branch). *For every $C^{3}$ profile $g$ satisfying the F-side hypotheses above (with no periodicity assumption), the normalized small-noise measures globally select the noncompact branch: the associated cells can be chosen so that $$\mu_{g,\varepsilon}\xrightarrow[\varepsilon\downarrow0]{\mathrm{BL}}\nu_g,$$ and $$\mu_{g,\varepsilon}\!\left(\bigcup_{z\in Z_g} I_z\right)=O(\varepsilon)
  \qquad(\varepsilon\downarrow0).$$ Here the implicit constant and the small-noise threshold depend only on $g$. In particular, the countable codimension-two part of the fibre receives vanishing mass. Equivalently, for every bounded Lipschitz $\phi$, $$\int\phi\,d\mu_{g,\varepsilon}\longrightarrow
 Q_g^{-1}\int_\mathbb{R}\phi(x,0)
 \frac{e^{-x^{2}/2}}{\sqrt{1+g(x)^{2}}}\,dx.$$*
:::

## Proof architecture

The proof separates into four estimates, each at the natural evidence scale $\varepsilon$. First, the sheet tube has a rescaled ambient integral converging to the line integral with normal-Jacobian weight in (4). Second, every root cell has mass $O(e^{-z^{2}/4}\varepsilon^{2})$, uniformly in $z$, and Gaussian packing makes their sum $O(\varepsilon^{2})$. Third, the literal exterior gap makes the remaining physical complement exponentially small. Fourth, the positive sheet limit normalizes the preceding estimates and yields both tightness and bounded-Lipschitz convergence. The next two sections prove these statements in this order; recording the scale separation explicitly is essential because the fibre contains strata of different normal codimension.

The four components are stated separately below so that the normalisation argument does not conceal a local or countable-family assumption.

::: {#lem:sheet-scaling .lemma}
**Lemma 2** (Sheet-tube scaling). *For every bounded continuous $\phi$ and $T=\{|y|\leq1/2\}$, $$\varepsilon^{-1}\int_T\phi\,p_\varepsilon\longrightarrow
 (2\pi)^{-1/2}\int_\mathbb{R}\phi(s,0)
 \frac{e^{-s^2/2}}{\sqrt{1+g(s)^2}}\,ds.$$*
:::

::: {#lem:root-cells .lemma}
**Lemma 3** (Countable root-cell contribution). *There is a constant $C_g>0$ such that, for every $z\in Z_g$ and every $\varepsilon>0$, $$\int_{I_z}p_\varepsilon\leq C_g e^{-z^2/4}\varepsilon^2.$$ Consequently $\int_{\bigcup_{z\in Z_g}I_z}p_\varepsilon=O(\varepsilon^2)$.*
:::

::: {#lem:exterior-suppression .lemma}
**Lemma 4** (Physical-complement suppression). *With $T=\{|y|\leq1/2\}$, $$\int_{T^c\setminus\bigcup_{z\in Z_g}I_z}p_\varepsilon
 \leq e^{-e_\rho/(2\varepsilon^2)}=o(\varepsilon).$$ The same estimate, up to multiplication by $\|\phi\|_\infty$, holds with a bounded test function in the integrand.*
:::

::: {#prop:measure-assembly .proposition}
**Proposition 3** (Normalization, tightness, and measure assembly). *The three preceding estimates imply $$\varepsilon^{-1}Z_{g,\varepsilon}\longrightarrow
 A_g=(2\pi)^{-1/2}\int_\mathbb{R}
 \frac{e^{-s^2/2}}{\sqrt{1+g(s)^2}}\,ds>0,$$ and $\mu_{g,\varepsilon}\to\nu_g$ weakly, hence in bounded-Lipschitz distance. Moreover $\{\mu_{g,\varepsilon}:0<\varepsilon\leq\varepsilon_0\}$ is uniformly tight for every sufficiently small $\varepsilon_0$, and $$\mu_{g,\varepsilon}\!\left(\bigcup_{z\in Z_g}I_z\right)=O(\varepsilon).$$*
:::

# Geometry supplied by literal profile hypotheses {#sec:geometry}

The exact identities underlying the proof are $$\begin{aligned}
 |F_g(s,h)|^{2}&=h^{2}\bigl(g(s)^{2}+(h-1)^{2}\bigr),\\
 |F_g(z+u,1+v)|^{2}&=(1+v)^{2}\bigl(g(z+u)^{2}+v^{2}\bigr),\quad z\in Z_g.
\end{aligned}$$ For $|h|\leq1/2$, the first identity is at least $h^{2}/4$. Hence the sheet has a uniform physical normal scale even though its Jacobian weight is not constant.

The following lemma records all global information used later. It is the point at which physical root separation and the literal exterior condition replace a separately assumed countable-atlas majorant. Set $$e_\rho=\min\{\rho^{4},(1-\rho)^{2}\eta^{2}\}>0.$$

::: {#lem:periodic-geometry .lemma}
**Lemma 5** (Uniform cells, Gaussian packing, and physical exterior gap). *The shared radius $\rho$ makes the cells $I_z$ pairwise disjoint, disjoint from $S=\mathbb{R}\times(-\rho,\rho)$, and $$|g(z+u)|\geq c|u|\qquad(z\in Z_g,\ |u|\leq\rho).$$ Moreover, $$|F_g(x,y)|^{2}\geq e_\rho
  \quad\text{for }(x,y)\notin S\cup\bigcup_{z\in Z_g}I_z.$$ In addition, $\sum_{z\in Z_g}e^{-z^{2}/4}<\infty$.*
:::

::: proof
*Proof.* The shared radius satisfies $\rho<d/4$, so the cells are disjoint, and the uniform coercivity is exactly the second F-side hypothesis. Each interval $[k,k+1]$ contains at most $\lceil1/d\rceil+1$ roots. Comparing root locations in that interval with $|k|$ yields $$\sum_{z\in Z_g}e^{-z^{2}/4}
 \leq (\lceil1/d\rceil+1)
 \sum_{k\in\mathbb Z}e^{-((|k|-1)_+)^{2}/4}<\infty.$$ This derives, rather than assumes, the only countable-family summability used below. For $(x,y)\in\bigl(S\cup\bigcup_{z\in Z_g}I_z\bigr)^{c}$, either $|y-1|\ge\rho$, in which case $|y|\ge\rho$ because the point lies outside $S$, and hence $|y(y-1)|^{2}\ge\rho^{4}$, or $|y-1|<\rho$. In the latter case $|y|\ge1-\rho$, and membership in the displayed complement gives $|x-z|\ge\rho$ for every $z\in Z_g$; hence $|y g(x)|^{2}\ge(1-\rho)^{2}\eta^{2}$. This proves the displayed exterior bound explicitly and produces a literal physical partition rather than a sum over overlapping charts. ◻
:::

#### Role of uniform separation.

Uniform separation is the geometric input that yields the Gaussian packing bound $\sum_{z\in Z_g}e^{-z^{2}/4}<\infty$. It is not sufficient by itself: the uniform local coercivity and the exterior residual gap are the other two ingredients used above. Proposition [5](#prop:escaping-sharpness){reference-type="ref" reference="prop:escaping-sharpness"} shows how global tightness can fail when this uniform residual control is lost, even though its integer zero set remains separated.

# Mixed-codimension preimage geometry and selection mechanism {#sec:selection-mechanism}

The limiting density in Theorem [1](#thm:preimage-selection){reference-type="ref" reference="thm:preimage-selection"} is not inserted by a heuristic coarea prescription. Its normal factor can be read directly from the residual. The derivative is $$DF_g(x,y)=
 \begin{pmatrix}
   y g'(x) & g(x)\\
   0 & 2y-1
 \end{pmatrix}.$$ At a point $(s,0)$ of the sheet, this has rank one and its nonzero singular value is $$J_S(s)=\sqrt{1+g(s)^2}.$$ Thus the standard normal-coordinate calculation would suggest the density "prior divided by $J_S$". The sheet-tube lemma below proves precisely this suggestion for the actual ambient measure, including its normalizing constant and the treatment of all competing regions. In particular, the factor $J_S^{-1}$ is a conclusion of the rescaled integral and not an additional weighting rule.

At an isolated fibre point $(z,1)$, $z\in Z_g$, the derivative instead has rank two and $$\det DF_g(z,1)=g'(z).$$ Under the F-side coercivity condition this full-rank local geometry yields a two-dimensional normal Gaussian integral, hence evidence of order $\varepsilon^2$. The sheet has only one normal direction and has evidence of order $\varepsilon$. This difference of normal dimension is the selection mechanism: after common normalization, the entire isolated family can survive only if its countable accumulation defeats the extra factor of $\varepsilon$. The Gaussian packing estimate rules that out in the present class.

::: remark
**Remark 4** (A scale comparison, not a pointwise comparison). *It would be incorrect to decide selection by comparing the energy at points of the two fibre components, since both energies vanish. The relevant quantities are the integrals over physical normal neighbourhoods. The sheet-tube substitution has one Jacobian factor $\varepsilon$, whereas an isolated cell has two. The proof below additionally shows that these local scales can be summed over the entire noncompact fibre without a hidden overlap or enumeration convention.*
:::

For later reference, set $$B_g:=\sum_{z\in Z_g}e^{-z^2/4}<\infty,
 \qquad
 A_g:=(2\pi)^{-1/2}\int_\mathbb{R}
 \frac{e^{-s^2/2}}{\sqrt{1+g(s)^2}}\,ds.$$ The first constant is derived in Lemma [5](#lem:periodic-geometry){reference-type="ref" reference="lem:periodic-geometry"}; the second is strictly positive because its integrand is strictly positive. They separate the global countable geometry from the selected sheet contribution.

::: {#cor:quantitative-allocation .corollary}
**Corollary 1** (Quantitative allocation after normalization). *For sufficiently small $\varepsilon$, there are constants $C_1,C_2,C_3>0$, depending only on $g$, such that $$Z_{g,\varepsilon}\geq C_1\varepsilon,
 \qquad
 \mu_{g,\varepsilon}\!\left(\bigcup_{z\in Z_g}I_z\right)\leq C_2\varepsilon,$$ and $$\mu_{g,\varepsilon}\!\left(T^c\setminus\bigcup_{z\in Z_g}I_z\right)
 \leq C_3\varepsilon^{-1}e^{-e_\rho/(2\varepsilon^2)}.$$*
:::

::: proof
*Proof.* The first assertion follows from the positive limit in Proposition [3](#prop:measure-assembly){reference-type="ref" reference="prop:measure-assembly"}. The root-cell estimate and the definition of $B_g$ give unnormalised mass at most $C_gB_g\varepsilon^2$; division by $C_1\varepsilon$ gives the second assertion. The exterior estimate is handled in exactly the same way. This corollary records a normalized-measure result; it is not used to prove the earlier unnormalised estimates. ◻
:::

# Global selection proof and theorem assembly {#sec:proof}

The F-side separation, coercivity and exterior-gap hypotheses have already supplied the constants and literal physical allocation in Lemma [5](#lem:periodic-geometry){reference-type="ref" reference="lem:periodic-geometry"}; the Gaussian root sum in that lemma is derived by packing, not assumed.

::: proof
*Proof of Lemma [2](#lem:sheet-scaling){reference-type="ref" reference="lem:sheet-scaling"}.* On $T=\{|y|\leq1/2\}$ use $x=s$, $y=\varepsilon u$. The exact change of variables gives, for a bounded continuous $\phi$, $$\varepsilon^{-1}\int_T\phi\,p_\varepsilon
 =(2\pi)^{-1}\int_{\{|\varepsilon u|\leq1/2\}}\phi(s,\varepsilon u)e^{-(s^{2}+\varepsilon^{2}u^{2})/2}
 e^{-u^{2}[g(s)^{2}+(\varepsilon u-1)^{2}]/2}\,ds\,du. \tag{3}$$ The integrand converges pointwise to $$\phi(s,0)e^{-s^{2}/2}e^{-u^{2}[1+g(s)^{2}]/2}$$ and, after multiplying by $\|\phi\|_\infty$, is dominated by $\|\phi\|_\infty e^{-s^{2}/2}e^{-u^{2}/8}$. Dominated convergence therefore yields $$\varepsilon^{-1}\int_T\phi\,p_\varepsilon\longrightarrow
 (2\pi)^{-1/2}\int_\mathbb{R}\phi(s,0)
 \frac{e^{-s^{2}/2}}{\sqrt{1+g(s)^{2}}}\,ds. \tag{4}$$ For clarity, the domination is uniform in the moving domain: on $|\varepsilon u|\leq1/2$ one has $(\varepsilon u-1)^{2}\geq1/4$ and $e^{-\varepsilon^{2}u^{2}/2}\leq1$, while outside that domain the integrand is defined to be zero. The displayed majorant is integrable on $\mathbb{R}^{2}$. Thus (4) is an ambient Lebesgue-integral limit, rather than a formal integration along the sheet. ◻
:::

::: proof
*Proof of Lemma [3](#lem:root-cells){reference-type="ref" reference="lem:root-cells"}.* For a root $z$, write $(x,y)=(z+u,1+v)$. Put $a=(1-\rho)^{2}\min\{c^{2},1\}>0$. The second displayed energy identity gives $$|F_g(z+u,1+v)|^{2}\geq
 a(u^{2}+v^{2}).$$ Moreover $(z+u)^{2}\geq z^{2}/2-u^{2}$. For every $\varepsilon>0$, the resulting Gaussian integral on $I_z$ is bounded by a constant $C_g$, independent of $z$ and $\varepsilon$, times $e^{-z^{2}/4}\varepsilon^{2}$: $$\int_{I_z}p_\varepsilon\leq C_g e^{-z^{2}/4}\varepsilon^{2}. \tag{5}$$ Indeed, $|u|,|v|\leq\rho$ and $(z+u)^{2}\geq z^{2}/2-u^{2}$ give $$\int_{I_z}p_\varepsilon\leq (2\pi)^{-1}e^{-z^{2}/4}e^{\rho^{2}/2}
 \int_{[-\rho,\rho]^{2}}e^{-a(u^{2}+v^{2})/(2\varepsilon^{2})}\,du\,dv
 \leq \frac{e^{\rho^{2}/2}}{a}e^{-z^{2}/4}\varepsilon^{2}.$$ Thus one may take $C_g=e^{\rho^{2}/2}/a$, which is independent of the physical root $z$ and of $\varepsilon$. Lemma [5](#lem:periodic-geometry){reference-type="ref" reference="lem:periodic-geometry"} gives $\sum_{z\in Z_g}e^{-z^{2}/4}<\infty$, and the full isolated contribution is $O(\varepsilon^{2})$. ◻
:::

::: proof
*Proof of Lemma [4](#lem:exterior-suppression){reference-type="ref" reference="lem:exterior-suppression"}.* Since $T^{c}\subset S^{c}$, Lemma [5](#lem:periodic-geometry){reference-type="ref" reference="lem:periodic-geometry"} applies on the remaining physical complement and gives $$\int_{T^{c}\setminus\bigcup_{z\in Z_g} I_z}p_\varepsilon\leq
 e^{-e_\rho/(2\varepsilon^{2})}=o(\varepsilon). \tag{6}$$ The same bounds hold after multiplication by a bounded $\phi$. ◻
:::

::: proof
*Proof of Proposition [3](#prop:measure-assembly){reference-type="ref" reference="prop:measure-assembly"} and Theorem [1](#thm:preimage-selection){reference-type="ref" reference="thm:preimage-selection"}.* Taking $\phi\equiv1$ in (4)--(6) gives $$\varepsilon^{-1}Z_{g,\varepsilon}\longrightarrow
 A_g:=(2\pi)^{-1/2}\int_\mathbb{R}
 \frac{e^{-s^{2}/2}}{\sqrt{1+g(s)^{2}}}\,ds>0. \tag{7}$$ Divide the corresponding numerator limit by (7). This proves weak convergence against every bounded continuous $\phi$; the bounded-Lipschitz metric metrizes weak convergence on the Polish space $\mathbb{R}^{2}$ (the same estimates also give uniform tightness: after truncating $|x|$ and retaining finitely many $I_z$, the complement is uniformly controlled by Gaussian-tail bounds or an exponentially small physical-complement bound). Finally (5), summed over $z$ and divided by the positive linear lower bound from (7), gives the asserted $O(\varepsilon)$ isolated normalized mass.

To spell out the tightness step, fix $\delta>0$. First choose $R$ so that the Gaussian tail in the sheet integral outside $[-R,R]$ is below a fixed multiple of $\delta$. The packing bound then leaves only finitely many cells $I_z$ with $|z|\le R+1$; the remaining cell contribution is bounded by the tail of $\sum_z e^{-z^{2}/4}$ times $O(\varepsilon^{2})$. After division by the positive linear evidence lower bound in (7), this tail is uniformly small for small $\varepsilon$. The physical complement is uniformly small by (6). Enlarging a compact rectangle to contain the finite sheet segment and the finitely many remaining cells gives a compact set of normalized-measure mass at least $1-\delta$. This proves the proposition, and its convergence and isolated-mass conclusions are exactly those of Theorem [1](#thm:preimage-selection){reference-type="ref" reference="thm:preimage-selection"}. ◻
:::

# Noncompact assembly: tails, tests, and constants {#sec:assembly-details}

This section makes explicit the two places at which noncompactness enters the proof. They are sometimes compressed into the phrase "apply Laplace's method and normalize", but that compression would be insufficient here: there is both an unbounded selected sheet and a countable collection of unselected cells. The required controls come from different sources.

First consider the sheet tail. The same rescaling used in the proof of Lemma [2](#lem:sheet-scaling){reference-type="ref" reference="lem:sheet-scaling"} gives, for every $R>0$, $$\begin{aligned}
 \int_{T\cap\{|x|>R\}}p_\varepsilon
 &\leq (2\pi)^{-1}\varepsilon
 \int_{|s|>R}e^{-s^2/2}\,ds
 \int_\mathbb{R}e^{-u^2/8}\,du\\
 &=: C_S\varepsilon\int_{|s|>R}e^{-s^2/2}\,ds.
\end{aligned}$$ Indeed, extend the rescaled window by zero outside $|\varepsilon u|\le1/2$ and use the same normal majorant as before. This is a uniform estimate rather than a consequence of pointwise convergence. It shows that the physical $x$-tail of the selected sheet is controlled directly by the Gaussian prior, independently of the behaviour of $g$ at infinity.

The second control is the tail of the root family. Let $$B_g(N):=\sum_{\substack{z\in Z_g\\|z|>N}}e^{-z^2/4}.$$ The packing argument proves $B_g(N)\downarrow0$ as $N\to\infty$, and the root-cell estimate gives $$
 \int_{\bigcup_{\substack{z\in Z_g\\|z|>N}} I_z}p_\varepsilon\leq C_gB_g(N)\varepsilon^2.
$$ These estimates are genuinely different. The preceding sheet-tail bound is an ambient Gaussian tail on a continuum; the root-tail bound is a Gaussian-weighted packing estimate on a discrete family. Neither can replace the other.

::: {#prop:compact-containment .proposition}
**Proposition 4** (Explicit compact containment). *For every $\delta>0$ there are $R,N<\infty$ and $\varepsilon_\delta>0$ such that the compact set $$K_{R,N}:=([-R,R]\times[-1/2,1/2])
 \cup\bigcup_{\substack{z\in Z_g\\|z|\le N}}\overline{I_z}$$ satisfies $$\mu_{g,\varepsilon}(K_{R,N})\geq1-\delta
 \qquad(0<\varepsilon\leq\varepsilon_\delta).$$*
:::

::: proof
*Proof.* By the positive limit for $\varepsilon^{-1}Z_{g,\varepsilon}$, decrease $\varepsilon_\delta$ if necessary so that $$
 Z_{g,\varepsilon}\geq \tfrac12 A_g\varepsilon
 \qquad(0<\varepsilon\leq\varepsilon_\delta).$$ Choose $R$ so that the preceding sheet-tail bound, divided by $\tfrac12 A_g\varepsilon$, is below $\delta/3$. Next choose $N$ with $2C_gB_g(N)/A_g<\delta/3$. The finitely many retained cells are contained in a compact rectangle because uniform separation makes $Z_g\cap[-N,N]$ finite. The root-tail bound together with the displayed denominator lower bound controls the normalized-measure mass of all other root cells by $\delta/3$. Finally the exterior estimate divided by that denominator lower bound tends to zero, so a further decrease of $\varepsilon_\delta$ bounds the remainder by $\delta/3$. The three regions cover $K_{R,N}^{c}$, proving the claim. ◻
:::

The order in this proof matters. One first chooses spatial truncations $R,N$ from quantities which do not depend on $\varepsilon$, and only then takes the small-noise threshold. Reversing that order would permit an $\varepsilon$-dependent compact set and would not prove tightness. This explicit order is also why a summable envelope cannot simply be inserted as a hidden assumption: the envelope must be derived in a form that is uniform in the relevant noise range.

For completeness, let $\phi$ be bounded and continuous. Split its unnormalised numerator into the sheet tube, the root cells, and the physical complement. Lemma [2](#lem:sheet-scaling){reference-type="ref" reference="lem:sheet-scaling"} supplies the first-order sheet limit; the other two pieces are bounded by $\|\phi\|_\infty$ times Lemmas [3](#lem:root-cells){reference-type="ref" reference="lem:root-cells"} and [4](#lem:exterior-suppression){reference-type="ref" reference="lem:exterior-suppression"}. Therefore $$\begin{aligned}
 \varepsilon^{-1}\int_{\mathbb{R}^2}\phi\,p_\varepsilon
 \longrightarrow (2\pi)^{-1/2}\int_\mathbb{R}\phi(s,0)
 \frac{e^{-s^2/2}}{\sqrt{1+g(s)^2}}\,ds.
\end{aligned}$$ The same formula with $\phi\equiv1$ gives the strictly positive denominator limit. Taking their quotient identifies the limiting functional with $\nu_g$. Since the ambient state space is Polish, convergence against every bounded continuous test is weak convergence, and hence convergence in the bounded-Lipschitz metric. Proposition [4](#prop:compact-containment){reference-type="ref" reference="prop:compact-containment"} is a separate quantitative certificate of the required noncompact tail control; it is included to make the probability-law step auditable without relying on an unnamed compactness theorem.

# Role and necessity of the profile hypotheses {#sec:assumption-boundaries}

The theorem uses three profile conditions because they exclude three distinct ways in which a local calculation can fail to globalize. We discuss these global roles in turn. First, uniform separation does not merely make root labels convenient: it converts the root set into a uniformly locally finite physical set and produces the Gaussian packing sum. If roots are allowed to accumulate in a bounded interval, a family of disjoint root-centred cells with a common radius is impossible; if their number grows too quickly in the tails, the root-cell contributions need not be summable under a specified prior.

Second, uniform local coercivity is equally indispensable. A simple zero at each individual root supplies a root-dependent linear lower bound, but the proof requires one constant $c$ for all cells. Without it, a sequence of flatter and flatter roots can have cell widths which compensate for the nominal codimension-two penalty. The escaping residual in Proposition [5](#prop:escaping-sharpness){reference-type="ref" reference="prop:escaping-sharpness"} is a concrete warning: its integer zeros remain separated and regular, but its slopes decay with the root index, so its normalized measure can leave every compact set along a suitable noise sequence.

Third, the exterior gap is a residual statement, not a measure-tail statement. It says that after the physically declared sheet strip and root cells have been removed, no low-energy channel remains. This is what turns the complement into the exponential term in Lemma [4](#lem:exterior-suppression){reference-type="ref" reference="lem:exterior-suppression"}. A weak condition such as "the zero set is closed" would not prevent a nonzero residual from becoming arbitrarily small far from the fibre, and could leave an additional competing near-minimizer family invisible to a local fibre description.

These boundaries also explain the scope of the result. The theorem is not a claim for arbitrary noncompact or stratified fibres, arbitrary priors, or arbitrary dimensions. It is a complete global preimage-selection theorem for a broad explicit residual class in which the physical allocation and all global tails can be derived. The sharpness example shows that this is not a cosmetic restriction, while Proposition [2](#prop:aperiodic-family){reference-type="ref" reference="prop:aperiodic-family"} shows that it is not restricted to periodic models or to a single trigonometric witness.

# Derivation of the selected coefficient and a reusable proof pattern {#sec:coefficient-template}

It is useful to isolate the calculation behind the coefficient in the limit, both as a check on constants and as a template for related mixed-codimension models. In the sheet tube, the exact normal substitution $y=\varepsilon u$ gives $$|F_g(s,\varepsilon u)|^2
 =\varepsilon^2u^2\bigl(g(s)^2+(\varepsilon u-1)^2\bigr).$$ For a fixed $s$, the small-noise normal energy therefore converges to $u^2(1+g(s)^2)$. The Gaussian integral in that normal coordinate is $$\int_\mathbb{R}e^{-u^2(1+g(s)^2)/2}\,du
 =\frac{\sqrt{2\pi}}{\sqrt{1+g(s)^2}}.$$ The two-dimensional prior contributes $(2\pi)^{-1}$. After the normal integration the coefficient in (4) is therefore $$\frac{(2\pi)^{-1/2}}{\sqrt{1+g(s)^2}}.$$ Its constant factor cancels under measure normalization, leaving the selected marginal density $q_g/Q_g$.

The same calculation can be expressed geometrically. The sheet tangent is the $x$-direction, and the image of a unit normal under $DF_g(s,0)$ has norm $J_S(s)=\sqrt{1+g(s)^2}$. Thus the coefficient is the ordinary Gaussian normal mass divided by the normal Jacobian. The direct rescaling proof is still needed: it justifies this geometric reading in an ambient noncompact measure, fixes the prefactor, and proves a domination estimate that is uniform in $s$.

The proof has a reusable sequence of obligations for a residual with several candidate components:

1.  identify a literal partition of the physical source space into selected tubes, competing cells, and a complement;

2.  compute the normal rescaling and an integrable domination on each selected component;

3.  obtain a uniform normal lower bound in every competing cell and derive a summable prior-weighted cell bound;

4.  prove a positive energy gap on the complement; and

5.  compare the resulting evidence orders before dividing by the actual common normalization.

The present theorem realizes all five steps without introducing a separate atlas measure. In particular, the countable sum occurs only after the physical root cells have been fixed, and its summand is dictated by the prior and the root-centred coordinate estimate.

There are two common but invalid shortcuts that this order avoids. The first is to calculate a local coarea weight on each stratum and then silently add the answers over an infinite family. Such a calculation provides no summability or tightness statement. The second is to normalize a selected component before verifying that the rest of the physical space is negligible. That produces a surrogate conditional law, not necessarily the limit of the ambient normalized measure. The sheet-tail bound, root-tail bound, and exterior estimate show why the two shortcuts happen to be valid in this model only after the required global estimates have been established.

The same proof pattern also clarifies what would have to change in higher dimension. A selected stratum of codimension $k$ normally produces an evidence factor $\varepsilon^k$ after a $k$-dimensional normal substitution. A competing stratum of larger codimension is suppressed only when its local coefficients can be summed and the complement has no comparable low-energy region. This statement is a guide rather than a claimed general theorem: the present paper proves it only for the explicit planar residual, where the normal forms, partition, and estimates are all available directly.

# Detailed verification of the sharpness mechanism {#sec:sharpness-details}

The escaping example is included to separate the theorem's global assumptions from the weaker assertion that every root is locally regular. At the integer root $n$ of $$H(x)=e^{-x^2/2}\sin(\pi x),$$ one has $|H'(n)|=\pi e^{-n^2/2}$. The standard local Laplace coefficient for the one-dimensional Gaussian prior is therefore $$\frac{(2\pi)^{-1/2}e^{-n^2/2}}{|H'(n)|}
 =\frac{(2\pi)^{-1/2}}{\pi},$$ which does not decay with $|n|$. This cancellation is the mechanism behind escape: the prior penalizes distant roots, but their increasingly small local slope cancels that penalty at the local evidence scale.

For $\varepsilon_N=e^{-N^2/2}/N^2$, the window radius $\varepsilon_N/|H'(n)|$ is at most a constant multiple of $N^{-2}$ for $1\le n\le N$. In particular, the windows used in Proposition [5](#prop:escaping-sharpness){reference-type="ref" reference="prop:escaping-sharpness"} can be chosen disjoint. On each such window Taylor's theorem keeps $|H|$ at noise scale while the Gaussian prior changes by a uniformly bounded factor: the relative displacement from $n$ is controlled by $n\varepsilon_N/|H'(n)|\leq(\pi N)^{-1}$. Hence every one of the $N$ windows contributes a common multiple of $\varepsilon_N$ to the unnormalised evidence. In contrast, a fixed compact set intersects only finitely many regular-root neighbourhoods, and its total evidence is at most a fixed multiple of $\varepsilon_N$.

After normalization, the fixed compact set has mass $O(N^{-1})$. This is a normalized-measure failure, not merely a failure of a formal series: the measures are actual normalized finite-noise Gaussian residual measures. It also pinpoints the failed F-side assumptions. Their roots remain uniformly separated, but neither a common local coercivity constant nor a positive exterior residual gap can persist because the amplitude $e^{-x^2/2}$ tends to zero. The example therefore does not contradict Theorem [1](#thm:preimage-selection){reference-type="ref" reference="thm:preimage-selection"}; it demonstrates why the theorem cannot be deduced from local regularity plus separation alone.

# Relation to existing results {#sec:sharpness}

The following proposition identifies the global obstruction that makes the uniform residual controls in the theorem necessary.

::: {#prop:escaping-sharpness .proposition}
**Proposition 5** (Local regularity does not imply global tightness). *Let $H(x)=e^{-x^{2}/2}\sin(\pi x)$ and, for $N\geq1$, set $\varepsilon_N=e^{-N^{2}/2}/N^{2}$. For $\varepsilon>0$, set $$Z^H_\varepsilon:=\int_\mathbb{R}(2\pi)^{-1/2}e^{-x^{2}/2}
 e^{-H(x)^{2}/(2\varepsilon^{2})}\,dx.$$ For a measurable set $A$, define $$\mu_N^H(A):=(Z^H_{\varepsilon_N})^{-1}
 \int_A (2\pi)^{-1/2}e^{-x^{2}/2}
 e^{-H(x)^{2}/(2\varepsilon_N^{2})}\,dx.$$ Then $\mu_N^H$ is the normalized Gaussian residual measure on $\mathbb{R}$ (equivalently, the induced posterior) with residual $H$ and noise $\varepsilon_N$. The function $H$ is smooth, every $n\in\mathbb Z$ is a regular zero, and $$\lim_{N\to\infty}\mu_N^{H}(K)=0
  \qquad\text{for every compact }K\subset\mathbb{R}.$$ Consequently $\{\mu_N^{H}:N\geq1\}$ is not tight and cannot have a bounded-Lipschitz probability-law limit along $N\to\infty$.*
:::

::: proof
*Proof.* The derivative formula gives $H'(n)=\pi(-1)^{n} e^{-n^{2}/2}\neq0$. Thus each integer root is locally regular, while its local Gaussian coefficient is independent of $n$: $$\frac{(2\pi)^{-1/2}e^{-n^{2}/2}}{|H'(n)|}
  =\frac{(2\pi)^{-1/2}}{\pi}.$$ Fix $a>0$ small and, for $1\leq n\leq N$, use the disjoint windows $[n-a\varepsilon_N/|H'(n)|,n+a\varepsilon_N/|H'(n)|]$. Taylor's theorem gives $|H(x)|\leq2a\varepsilon_N$ on those windows for all sufficiently large $N$; the Gaussian prior changes by a bounded factor there because $n\varepsilon_N/|H'(n)|\leq(\pi N)^{-1}$. In the unnormalised convention used in this paper, every window contributes at least $c\varepsilon_N$, so $Z^H_{\varepsilon_N}\geq cN\varepsilon_N$. On the other hand, for a fixed compact $K$, a finite nearest-integer cell cover and the lower slope of $H$ on each cell give $$\int_K(2\pi)^{-1/2}e^{-x^{2}/2}e^{-H(x)^{2}/(2\varepsilon_N^{2})}\,dx
 \leq C_K\varepsilon_N.$$ Thus $\mu_N^{H}(K)\leq C_K/(cN)\to0$. The Lean supplement uses the normalization-equivalent $N(0,\varepsilon_N^{2})$ likelihood: it therefore checks the same normalized measure and its non-tightness, while its unnormalised window and evidence bounds differ from those displayed here by one common positive $\varepsilon_N$-dependent factor. The example lies outside the uniformly-separated profile class, so it is a sharpness boundary rather than a false counterexample to Theorem [1](#thm:preimage-selection){reference-type="ref" reference="thm:preimage-selection"}. ◻
:::

The contribution is a complete global preimage-selection theorem for a periodicity-free uniformly separated profile class with mixed normal codimensions. The discrete-dynamical-systems viewpoint supplies the fixed point and its preimage geometry [Katok--Hasselblatt, 1995]. Stuart gives the Bayesian inverse-problem baseline [Stuart, 2010]; Léger--Vialard give a regular geometric-Laplace benchmark [Léger--Vialard, 2023]; and Minea--Păltănea show that countably many extrema require a genuine tail analysis [Minea--Păltănea, 2015]. Recent residual-posterior work establishes determinant-corrected limits for a unique smooth graph with nonsingular state Jacobian [Cottom--Olsson, 2026]; CoCoS treats the regular full-row-rank coarea/Fixman limit [Xu et al., 2026]; and manifold lifting studies the regular constrained posterior geometry [Au--Graham--Thiery, 2023]. Ievlev's recent stratified theory uses a compact finite stratification and a supplied adapted normal-cell disintegration [Ievlev, 2026].

Unlike those regular, unique-graph, or compact-finite frameworks, Theorem [1](#thm:preimage-selection){reference-type="ref" reference="thm:preimage-selection"} treats a fibre with a noncompact sheet, a countably infinite competing family, and two normal codimensions. Ievlev's compact base cannot accommodate the noncompact sheet here, while the unique-graph assumption of Cottom--Olsson fails because the present fibre has mixed normal codimensions. The physical allocation, Gaussian-tail control, and exterior gap are all derived from verifiable F-side separation and residual geometry. The result is established for this explicit, periodicity-free model class; it is not presented as a theorem for every noncompact stratified measure.

# Dynamical-systems content and limits of transfer {#sec:analytic-position}

The dynamical-systems content of the result is the global geometry of a fixed-point preimage under a skew-product map. The map supplies the base fixed point, its two preimage levels, and the profile-indexed decomposition into competing components. The Gaussian residual measure then supplies a perturbative way to compare those components. None of these viewpoints alone supplies the displayed theorem: Bayesian inverse-problem theory provides the finite-noise measure and its small-noise question [Stuart, 2010]; geometric Laplace and coarea calculations explain the local normal-Jacobian factor at a regular component [Léger--Vialard, 2023; Au--Graham--Thiery, 2023]; and results on countably many extrema show that infinitely many local contributions require a separate global tail argument [Minea--Păltănea, 2015].

For a compact regular constraint manifold, a finite atlas and a uniform normal neighbourhood are often available from compactness. In that setting local coarea coefficients can be patched by finitely many charts. Here the sheet is noncompact and the other component has infinitely many physical pieces, so compactness cannot supply either the root-cell summation or the tail needed for a probability law. The standard Gaussian prior is not a decorative choice: its $x$-tail is used twice, once for the continuous sheet tail and once as the derived weight in the discrete packing estimate.

The theorem should also be distinguished from a result about one unique graph of constraint solutions. A unique-graph hypothesis produces one local normal structure, whereas $F_g^{-1}(0,0)$ contains both a sheet and isolated points. The two components cannot be combined by a single fixed-rank Jacobian determinant. Their relative contribution is determined only after their normal Gaussian integrals are compared at the evidence scale. This is why the dynamical conclusion is a global preimage-component selection law rather than merely a formula for an unnormalized local coefficient.

Recent stratified approaches are valuable comparators, but the theorem makes no claim to subsume them. A compact finite stratification with a supplied adapted normal-cell disintegration begins from global structural information of a different type [Ievlev, 2026]. In the present class, the physical allocation, root summability, and exterior estimate are derived directly from the scalar residual profile. Conversely, the argument here does not provide a general measurable normal atlas, a coarea disintegration for arbitrary nonlinear maps, or a theorem for variable-dimensional strata in arbitrary ambient dimension.

The precise transfer lesson is therefore modest but useful. If a new residual admits (i) an exact sheet-tube rescaling with an integrable majorant, (ii) physical competing cells with a uniform normal lower bound, (iii) a prior-weighted sum of their local coefficients, and (iv) a literal low-energy exclusion on the remaining complement, then the architecture of Sections [7](#sec:proof){reference-type="ref" reference="sec:proof"}--[8](#sec:assembly-details){reference-type="ref" reference="sec:assembly-details"} can be reused. The verification of these four inputs is model-specific. It cannot be replaced by saying that all roots are "regular", or that a formal atlas has been named.

## Why the selection measure is an ambient law

Another boundary concerns the object that converges. The limiting measure $\nu_g$ is supported on a one-dimensional set, while every $\mu_{g,\varepsilon}$ is an absolutely continuous probability measure on $\mathbb{R}^2$. The convergence is therefore not equality of densities on a fixed reference measure; it is weak convergence of ambient probability measures. The rescaling in Lemma [2](#lem:sheet-scaling){reference-type="ref" reference="lem:sheet-scaling"} retains the ambient normal variable long enough to prove the limit against $\phi(s,\varepsilon u)$. Only after integration and normalization does the limit become a measure carried by the sheet.

This distinction prevents two further ambiguities. First, a change in a symbolic branch allocation is irrelevant unless it changes the actual ambient integral. Second, an unnormalised asymptotic coefficient is not itself a component-selection statement: the competing evidence and the denominator must be controlled on the same noise scale. The explicit use of $Z_{g,\varepsilon}$ and the compact-containment proposition ensure that both points are resolved in the theorem rather than delegated to informal Laplace terminology.

# Conclusion {#sec:conclusion}

We have analyzed the one-step preimage of the fixed point $(0,0)$ for the skew-product map
\[
F_g(x,y)=\bigl(yg(x),y(y-1)\bigr).
\]
Under uniform separation of the roots, uniform local coercivity, and an exterior residual gap, this preimage contains a globally selected noncompact codimension-one branch together with a countable family of codimension-two preimages whose normalized contribution is $O(\varepsilon)$. The limiting law is therefore supported on the noncompact branch and is determined by the normal Jacobian factor produced by the ambient rescaling.

The role of the Gaussian measure is to provide a quantitative perturbation mechanism for comparing these preimage components. The essential work is global: the root-cell contributions must be summed, the physical complement must be excluded, and the resulting normalized measures must be shown to be tight. The escaping example demonstrates that separation and pointwise regularity alone do not provide these controls.

The result is deliberately a theorem about preimage geometry and perturbative component selection. It does not assert a general theory of noncompact stratified fibres, nor does it concern forward asymptotic dynamics. Its reusable content is the proof architecture: identify a literal physical decomposition, establish componentwise normal estimates, derive a summable tail bound, and compare the evidence scales before normalization.

# Supplementary formal verification

The supplementary Lean development checks selected algebraic identities and geometric inequalities used by the analytic proof, including the exact one-step preimage decomposition, the residual energy identities, the common cell geometry, and the escaping-profile calibration. These files are supporting checks rather than a replacement for the paper's argument.

The global countable-family packing estimate, the noncompact dominated-convergence step, normalization, tightness, and bounded-Lipschitz convergence remain analytic results proved in the manuscript. Module-to-claim links, exact commands, and trusted-boundary information are provided separately with the supplementary material.


## References

1. A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of
   Dynamical Systems*, Encyclopedia of Mathematics and its Applications 54,
   Cambridge University Press, Cambridge, 1995.
2. J. Stark, *Invariant graphs for forced systems*, Physica D: Nonlinear
   Phenomena **109** (1997), 163--179.
   <https://doi.org/10.1016/S0167-2789(97)00167-X>
3. A. M. Stuart, *Inverse problems: a Bayesian perspective*, Acta Numerica
   **19** (2010), 451--559. <https://doi.org/10.1017/S0962492910000061>
4. F. Léger and F.-X. Vialard, *A geometric Laplace method*, Pure and Applied
   Analysis **5** (2023), 1041--1080.
   <https://doi.org/10.2140/paa.2023.5.1041>
5. B. Minea and E. Păltănea, *Laplace's method for the case of a countably
   infinite set of global maximum points*, Bull. Math. Soc. Sci. Math.
   Roumanie **58(106)** (2015), 81--94.
6. P. Ievlev, *Laplace asymptotics near stratified minimum sets*,
   arXiv:2608.02626 (2026).
7. A. Au, M. M. Graham, and A. H. Thiery, *Manifold lifting*, JRSSB **85**
   (2023), 757--784. <https://doi.org/10.1093/jrsssb/qkad023>
8. J. Xu, Y. Wu, D. Zeng, J. Paisley, and Q. Zhao, *The right measure for
   physics-constrained generation*, arXiv:2606.04804 (2026).
9. J. Cottom and E. Olsson, *Constraint residuals, graph posteriors, and
determinant-corrected full-space targets*, arXiv:2606.09594 (2026).
