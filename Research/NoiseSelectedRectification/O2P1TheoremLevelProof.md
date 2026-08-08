# O2 theorem-level proof: nonproper clean Gaussian posterior selection

Status: **complete analytic proof plan under the displayed P1 hypotheses;
not a Lean theorem and not an assertion that bare clean fibres satisfy those
hypotheses.**  This is the one proof route intended for expert review.  It
connects the local clean-tube calculation, the single derived `G_q` integral,
the physical allocation, and the normalized posterior law.  It must be read
together with `P1_EXACT_THEOREM_TARGET.md`; no statement in this note promotes
a radial witness, a conditional Lean assembly lemma, or standard coarea
infrastructure to an independent theorem.

## The theorem to prove

Let \(F:\mathbb R^d\to\mathbb R^m\) be `C^3`, let \(y\in\mathbb R^m\),
and let

\[
 \mu_\epsilon(dx)=Z_\epsilon^{-1}\pi(x)(2\pi\epsilon^2)^{-m/2}
 \exp\{-|F(x)-y|^2/(2\epsilon^2)\}\,dx. \tag{1}
\]

Assume exactly the five admissible conditions in
`P1_EXACT_THEOREM_TARGET.md`: countably clean strata, local normal tubes with
the stated \((a,L,\rho,D,J)\) fields, literal low-level coverage, physical
allocation traces/incidence, one finite tagged `G_q` integral, and positive
finite leading mass.  If \(r_*\) is the minimum normal rank, then

\[
 \epsilon^{m-r_*}Z_\epsilon\longrightarrow
 \Lambda=(2\pi)^{(r_*-m)/2}
 \sum_{\alpha:r_\alpha=r_*}
 \int_{S_\alpha}\frac{\pi(s)}{J_\alpha(s)},d\mathcal H^{d-r_*}(s),
 \tag{2}
\]

and \(\mu_\epsilon\) converges in bounded-Lipschitz distance to the
probability law \(\nu_*/\Lambda\), where \(\nu_*\) is the measure in the
target document.  For an admissible Banach observable, the same proof is run
with the prescribed norm-growth version of `G_q`.

The theorem is intentionally conditional on *intrinsic, checkable*
noncompact geometry.  Cleanliness alone cannot imply the complement part:
`P1EscapedNearLevelObstruction.lean` checks a regular fibre with near-level
points escaping every fixed tube.

## Step 1 — local clean normal coordinates and the coefficient

Fix a relatively compact cell \(C_i\subset S_\alpha\) of rank
\(r_i=r\).  The clean-fibre implication gives a rank-\(r\) local defining
submersion after projection onto `range DF(s)`.  Choose a smooth orthonormal
normal frame only on this smooth chart, and use the tubular map

\[
 \Phi_i(s,v)=s+\sum_{k=1}^r v_k e_{i,k}(s).
\]

The tubular-neighbourhood theorem gives a one-to-one `C^2` normal map after
shrinking the cell; ordinary coordinate COV gives

\[
 dx=j_i(s,v)\,d\mathcal H^{d-r}(s)\,dv,\quad j_i(s,0)=1. \tag{3}
\]

Taylor's theorem gives

\[
 F(\Phi_i(s,v))-y=A_i(s)v+R_i(s,v),\quad
 |R_i(s,v)|\le L_i(s)|v|^2. \tag{4}
\]

The map \(A_i(s)=DF(s)|_{N_sS_\alpha}\) is injective because
\(N_sS_\alpha\cap\ker DF(s)=\{0\}\).  In orthonormal normal and
derivative-range coordinates,

\[
 J_i(s)=\sqrt{\det(A_i(s)^*A_i(s))},\qquad
 dv=\epsilon^rJ_i(s)^{-1}dw,
 \quad w=A_i(s)v/\epsilon. \tag{5}
\]

This is the correct rank-\(r\) coefficient.  It does **not** use
\(\sqrt{\det(DFDF^*)}\), which is zero when the full output rank exceeds
the stratum rank.  The linear content of (5) is Lean-checked in
`P1CleanStratumLocalGeometry.lean`; the clean-fibre and tubular parts are
standard external differential topology, recorded with sources and exact
scope in `O2NonlinearCoareaDisintegrationProofBridge.md`.

## Step 2 — one allocated chart has its true Gaussian limit

Let \(B_i\) be the physical disjoint allocation inside the chart tube, and
let \(b_i(s)\) be its a.e. normal trace.  For bounded continuous \(f\), (3)--(5)
turn its allocated numerator into

\[
\begin{aligned}
 &\epsilon^{m-r}\!\int_{B_i} f(x)\pi(x)K_\epsilon(F(x)-y)\,dx\\
 &= (2\pi)^{-m/2}\!\int_{C_i}\!\int
 1_{B_i}(\Phi_i(s,\epsilon A_i(s)^+w))
 f(\Phi_i(s,\epsilon A_i(s)^+w))\\
 &\quad\cdot\frac{\pi(\Phi_i(s,\epsilon A_i(s)^+w))
              j_i(s,\epsilon A_i(s)^+w)}{J_i(s)}
 e^{-\lvert w+\epsilon^{-1}R_i(s,\epsilon A_i(s)^+w)\rvert^2/2}
 1_{\{\epsilon A_i(s)^+w\in B_{\rho_i}\}}\,dw\,d\mathcal H^{d-r}(s).
 \tag{6}
\end{aligned}
\]

For fixed \((s,w)\), every factor in (6) converges to its zero-normal value.
The chart must be Hausdorff-normalized, so `Phi_i(s,0)=s` and
`j_i(s,0)=1` almost everywhere; otherwise the leading coefficient below
would contain `j_i(s,0)`. The allocation factor converges to \(b_i(s)\).
The effective radius
\(\rho_{\rm eff}\le a/(2(L+1))\) prevents nonlinear cancellation: directly
from (4),

\[
 \frac{|R_i(s,v)|}{|A_i(s)v|}\le \frac{L_i(s)|v|}{a_i(s)}\le\frac12
 \quad (|v|\le\rho_{\rm eff}). \tag{7}
\]

Thus the exponential in (6) is bounded by \(e^{-|w|^2/8}\).  Notice that
this argument uses the ratio \(|R|/|Av|\), not the false implication
\(|A^+w|\le|w|/a\Rightarrow \epsilon|w|/a\le\rho\).  The latter would
lose control for an anisotropic map with a large top singular value.

Write (D_i^\sharp=\max(1,D_i)), unless the chart construction has already
proved a unit Hausdorff-normal Jacobian at zero normal coordinate. This safe
distortion, together with the literal count (o_i\ge1) on a live cell, gives
an integrable chart majorant and controls the zero-normal coefficient:

\[
 \|f\|_\infty\,(2\pi)^{-m/2}
 \frac{\pi(s)D_i^\sharp(s)}{J_i(s)}e^{-|w|^2/8}. \tag{8}
\]

Dominated convergence therefore yields the exact local limit

\[
 (2\pi)^{(r-m)/2}
 \int_{C_i}b_i(s)f(s)\frac{\pi(s)}{J_i(s)}
 \,d\mathcal H^{d-r}(s). \tag{9}
\]

For \(r>r_*\), multiplication by \(\epsilon^{r-r_*}\) makes the same local
term vanish.  This proves a local posterior statement, not yet a law-level
theorem.

## Step 3 — derive the countable majorant from one geometry integral

Put the cells into the tagged direct-sum measure space

\[
 (\mathcal C,\lambda)=\left(\bigsqcup_iC_i,
 \sum_i\mathcal H^{d-r_i}\llcorner C_i\right),
\]

and define the one Borel `G_q` field from the target statement, using the
safe (D_i^\sharp) rather than an unverified raw-supremum lower bound. Its
restriction masses \(M_i\) satisfy

\[
 \sum_iM_i=\int_{\mathcal C}G_q\,d\lambda<\infty. \tag{10}
\]

The local calculation, (7), and (8) imply for all bounded tests

\[
 \epsilon^{m-r_*}|N_{\epsilon,i}(f)|
 \le C_m\epsilon^{r_i-r_*}M_i\le C_mM_i. \tag{11}
\]

The constant is uniform because \(r_i\in\{0,\ldots,\min(d,m)\}\).  Hence

\[
 \sup_{0<\epsilon\le1}\epsilon^{m-r_*}
 \sum_{i>N}|N_{\epsilon,i}(f)|\le C_m\sum_{i>N}M_i\to0. \tag{12}
\]

This is the required `N`-then-\(\epsilon\) control.  It is a conclusion of
the one integral, not a second `Summable` assumption.  Its measure-theoretic
core is formalized in `P1GqIntrinsicCellTail.lean` and
`P1NoncompactAtlasDerivedTail.lean`.

## Step 4 — allocation traces reassemble the fibre, not merely charts

The trace assumption is a Borel nonnegative family, extended by zero off its
cell, with

\[
 \sum_{i:r_i=r_\alpha}b_i(s)=1
 \quad\text{for \(\mathcal H^{d-r_\alpha}\)-a.e. }s\in S_\alpha. \tag{13}
\]

For every integrable fibre coefficient \(g\), the exact identity is

\[
 \sum_i\int b_i(s)g(s)\,d\lambda(s)=\int g(s)\,d\lambda(s). \tag{14}
\]

`P1AllocationTracePartition.lean` proves (14) from measurability,
nonnegativity and an a.e. `HasSum = 1`; it derives the necessary domination
rather than presuming that the chart integrals are summable.
`P1PhysicalBaseTraceAdapter.lean` now derives exactly this base partition
from a Borel least-index allocation once the clean-fibre atlas has an a.e.
base cover. Consequently, (9) summed over minimum-rank cells is the unique
fibre measure in (2), not a duplicated chart cover. The physical incidence
hypothesis is still needed to prove that an epsilon-dependent normal-tube
allocation has this limiting base trace and to establish the local allocated
limit; it cannot be replaced by a least-index declaration without that
normal-direction argument.

## Step 5 — the literal complement and normalized posterior

By low-level coverage,
\(F^{-1}(B(y,\delta))\subset U=\bigcup_iU_i\).  On the literal physical
complement \(U^c\), \(|F-y|\ge\delta\), so the probability prior gives

\[
 \epsilon^{m-r_*}W_\epsilon(U^c)
 \le (2\pi)^{-m/2}\epsilon^{-r_*}
 e^{-\delta^2/(2\epsilon^2)}\longrightarrow0. \tag{15}
\]

Equations (9), (12), (14), and (15), with `f=1`, prove (2).  Positivity of
the leading coefficient supplies an eventually nonzero denominator.  With a
bounded-Lipschitz \(f\), the identical argument gives the numerator limit;
division proves

\[
 \int f\,d\mu_\epsilon\to \Lambda^{-1}\int f\,d\nu_*.
\]

That is bounded-Lipschitz convergence of the **actual normalized ambient
posterior**, with no discarded complement or branchwise surrogate law.

## Variable-codimension rescaled law

If the stronger tagged normal-coordinate law is desired, map every physical
allocated tube to `(chart tag, s, A_i(s)v/epsilon)` and map its literal
complement to a cemetery point.  The finite mixed-codimension instance now
does this with a true `withDensity` posterior and a measurable total map in
`P1MixedCodimensionFullRescaledLaw.lean`.  In the general theorem, repeat
Steps 2--5 for bounded-Lipschitz tests on the tagged Polish space, using the
same `M_i` tail; `P1StratifiedTaggedPosteriorLaw.lean` supplies the precise
reassembly theorem and now consumes the concrete trace-partition identity.

Returning from this rescaled law to ambient coordinates requires a separate
finite-head-plus-tail argument because the inverse tubular map depends on
\(\epsilon\).  It is **not** an application of the fixed-map continuous
mapping theorem.  The ambient conclusion above avoids this extra step; the
rescaled conclusion must retain it as an explicit gate.

## What remains to turn this proof plan into a completed O2 theorem

The displayed proof is complete once the P1 hypotheses are instantiated for
a genuinely nonproper countable clean class and the external clean-tube
lemmas are written in manuscript form with every regularity and measurability
detail.  The repository presently has:

* a full one-chart nonconstant-J posterior (`P1VariableJacobianPosteriorLaw`);
* a full finite variable-codimension actual-law witness
  (`P1MixedCodimensionFullRescaledLaw`);
* a radial countable witness with derived fixed-atlas source geometry, a
  literal radial \(\pi/J\) coefficient, and a conservative `G_q`-type series
  (`P1RadialFixedAtlasIntrinsicGq`, `P1RadialLiteralCoareaCoefficient`).

It does **not** yet have a general physical proof of smooth-atlas
trace/incidence conditions or a nonlinear Hausdorff/coarea disintegration for
the selected countably clean class.  The radial calculation therefore remains
a witness, not a completed new theorem or a reason to begin O3/O4.
