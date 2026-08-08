# O2 single-geometric-integral atlas bridge

## Scope

This note fixes the noncompact bookkeeping required after the local
normal-bundle/coarea estimate.  It does **not** assume a branchwise summable
envelope and it does not claim to prove the still-open nonlinear coarea
formula.  Its Lean counterpart is
`P1SingleIntegralEnergyAtlasBridge.lean`.

Let `C_i` be the least-index allocated, pairwise-disjoint pieces of a
countable normal atlas on the clean fibre (or on its disjoint union of
strata).  With the appropriate Hausdorff measure on each piece, put

\[
 g_q(s)=\frac{\pi(s)}{J(s)}\,o(s)D^\sharp(s)
 \left[1+\rho_{\rm eff}(s)^{-q}
 +\left(\frac{L(s)+1}{a(s)}\right)^q
 +\left(\frac{L(s)+1}{a(s)^2}\right)^q\right].
\]

Here the raw distortion is
\(D(s)=\sup_{|v|\le\rho_{\rm eff}(s)}
\pi(\Phi(s,v))j_\Phi(s,v)/\pi(s)\), and the safe field is
\(D^\sharp=\max(1,D)\). The normal chart is required to use intrinsic
Hausdorff base measure and orthonormal normal coordinates with
`Phi(s,0)=s`, `j_Phi(s,0)=1` almost everywhere; otherwise the leading
coefficient is `pi*j_Phi(s,0)/J`, not `pi/J`. The *single* global assumption is `g_q >= 0` and
\(G_q=\int g_q\,d\lambda<\infty\), where `lambda` is the disjoint
stratified Hausdorff measure.  Define, rather than assume,
\(M_i=\int_{C_i}g_q\,d\lambda\).  Countable additivity gives

\[
 \sum_i M_i=\int_{\cup_i C_i} g_q\,d\lambda\le G_q,
 \qquad \sum_{i\ge N}M_i\longrightarrow0.
\]

The only local analytic input needed for the tail is a genuinely derived
coarea/normal-chart bound, uniform at small positive noise,
\(0\le T_{\epsilon,i}\le C M_i\).  Consequently

\[
 \sup_{0<\epsilon<\epsilon_0}\sum_{i\ge N}T_{\epsilon,i}
 \le C\sum_{i\ge N}M_i\longrightarrow0.
\]

Thus `Summable M` is a theorem, not a premise.  The Lean bridge leaves the
local inequality visible as `local_coarea_bound`; it must be proved from the
actual Hausdorff-normalized chart, Gram factor, prior, safe distortion, and the two distinct physical
and rescaled remainder costs.

## Literal near-level complement

The tail above controls only allocated charts.  It cannot control the
literal uncovered set `U^c`, where `U` is the union of chart images.  A
separate, checkable condition is required:

\[
 F^{-1}(B(y,\sqrt\delta))\subset U\quad\text{for some }\delta>0.
\]

Equivalently, the true residual energy \(E(x)=\|F(x)-y\|^2\) satisfies
\(E\ge\delta\) on `U^c`.  Then for every fixed finite normal exponent `r`,

\[
 \epsilon^{-r}\int_{U^c}\pi(x)e^{-E(x)/(2\epsilon^2)}dx
 \le \epsilon^{-r}e^{-\delta/(2\epsilon^2)}\to0.
\]

This is an actual likelihood integral, not a field called `complementMass`.
The Lean theorem also retains the exact evidence reassembly: allocated-chart
series plus this literal complement.

## Why cleanness alone does not supply the condition

Take \(F:\mathbb R^2\to\mathbb R\),
\(F(x,y)=e^{-x^2}y\), at target zero.  Its zero fibre is
\(S=\mathbb R\times\{0\}\), and
\(DF(x,0)=(0,e^{-x^2})\) has rank one at every point of `S`; hence the fibre
is clean.  But for every fixed \(0<\rho<1\), the tube
\(U_\rho=\{|y|<\rho\}\) omits \((n,1)\), while
\(F(n,1)=e^{-n^2}\to0\).  There is therefore no positive residual gap on
that fixed local atlas complement.

This does not prove that every posterior limit fails: a prior tail might
still make the escaped region negligible.  It proves the precise logical
point needed here: clean local fibres do **not** imply the gap-based
complement theorem.  One must verify low-energy coverage, or prove a
different explicit escape estimate.

One valid alternative is an escape-calibrated split: choose measurable
`K_epsilon` and `delta_epsilon>0` with
\(E\ge\delta_\epsilon\) on \(U^c\setminus K_\epsilon\), and verify

\[
 \epsilon^{-r}\mu(K_\epsilon)\to0,
 \qquad
 \epsilon^{-r}e^{-\delta_\epsilon/(2\epsilon^2)}\to0.
\]

Splitting the actual complement integral gives the desired decay.  This is
weaker than a fixed gap but remains a falsifiable geometric/prior condition;
it must not be replaced by an unexamined summable sequence.

## Exact boundary

The bridge closes the countable-tail and literal-complement bookkeeping only.
To instantiate it for general nonlinear `F`, O2 still needs the measurable
normal atlas, the nonlinear coarea expansion with the correct
\(\sqrt{\det(A^*A)}\) factor, the local bound `T_{epsilon,i} <= C M_i`, and
one of the stated complement conditions.  Bounded-Lipschitz posterior-law
reassembly can use this result only after those inputs and the fixed-head
limits have been proved.
