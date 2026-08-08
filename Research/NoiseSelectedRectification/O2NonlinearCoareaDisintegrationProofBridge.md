# O2 nonlinear coarea and posterior-disintegration proof bridge

Status: **source-checked external analytic bridge; not a Lean theorem.** This
note records exactly what standard coarea theory supplies and, equally
importantly, what it does not supply for the active P1 claim. It must not be
cited as completing O2.

## Verified source statements

For a locally Lipschitz map from an \(n\)-dimensional \(C^1\) submanifold
\(M\) to \(\mathbb R^{m}\), \(m\le n\), [Simon, *Introduction to Geometric
Measure Theory*, Ch. 2, §7, Theorem 7.3 (pp. 76--80)](https://math.stanford.edu/~lms/ntu-gmt-text.pdf)
states the coarea identity with fibre measure
\(\mathcal H^{n-m}\llcorner(M\cap f^{-1}(y))\). Its displayed definitions
(7.1)--(7.2) give

\[
 J_Mf(x)=\sqrt{\det\bigl(\langle\nabla_M f_i(x),\nabla_M f_j(x)\rangle\bigr)_{i,j=1}^m}.
\]

For \(M=\mathbb R^d\), this is exactly

\[
 J_mF(x)=\sqrt{\det(DF(x)DF(x)^*)}.
\]

The source also records measurability of the fibre Hausdorff mass before the
theorem. The primary classical reference is H. Federer, *Geometric Measure
Theory* (1969), §3.2.22; the [Springer record](https://doi.org/10.1007/978-3-642-62010-2)
identifies the reprint. The theorem-number attribution and the measurable
fibre statement are independently indexed by the [Encyclopedia of
Mathematics entry](https://encyclopediaofmath.org/wiki/Coarea_formula), which
also points to Evans--Gariepy §3.4.2--3.4.3. As a supplementary modern
source, Cibotaru--de Lira, [arXiv:1305.2968](https://arxiv.org/abs/1305.2968),
§3 Proposition 3.3 and §4 Theorem 4.4, gives the smooth-chart and Lipschitz
coarea versions with general volume densities.

Consequently, on an open regular region \(U\), for a nonnegative prior density
\(p\) and Borel \(A\subset U\), the **external** derivation is

\[
 \int_Ap(x)\,dx=
 \int_{\mathbb R^m}\int_{A\cap F^{-1}(y)}
       \frac{p(x)}{J_mF(x)}\,d\mathcal H^{d-m}(x)\,dy. \tag{C}
\]

Here \(F\) must be locally Lipschitz (a \(C^1\) map is handled by a countable
relatively-compact exhaustion) and \(J_mF>0\) on \(U\). Defining the inner
integral to be \(K_y(A)\), the standard normalization
\(q(y)=K_y(U)\), \(\kappa_y=K_y/q(y)\) on \(0<q(y)<\infty\), turns (C) into a
regular conditional-law candidate. Measurability of all set sections plus
monotone approximation is still needed to make \(K\) a kernel; it is not
enough to write a pointwise density quotient.

## Exact relation to the current Lean tree

* `P1FiniteDimensionalSubmersionNormal.lean` proves, at **every** finite
  rank, that the true restriction
  \(DF(x)|_{(\ker DF(x))^\perp}\) is injective and carries the positive
  rectangular factor \(\sqrt{\det(A^*A)}\).  This is the factor appropriate
  to a clean rank-\(r\) stratum.  By contrast,
  `P1FiniteOutputNormalGram.lean` proves
  \(\sqrt{\det(DFDF^*)}\) only on the full-output-rank locus; it must not be
  substituted on a rank-deficient stratum, where that (m\)-dimensional
  determinant is zero.
* `P1GeneralBorelOrthonormalNormalFrame.lean` now supplies Borel ambient
  Gram--Schmidt vector fields whose **nonzero, rank-dependent subfamily** is
  an orthonormal frame of \((\ker DF(x))^\perp\) at every point.  This is a
  measurable partial frame, not yet a single constant-rank chart family.
* `P1LocalNormalChartCoV.lean` proves ordinary square-chart COV **conditional
  on** a determinant factorization. It deliberately does not assert (C), a
  Hausdorff-fibre formula, or a nonlinear disintegration.
* The pinned Mathlib tree has Rademacher
  (`Mathlib.Analysis.Calculus.Rademacher`) and linear Haar disintegration
  (`MeasureTheory.Measure.Haar.Disintegration`), and standard-Borel
  conditional kernels (`Probability.Kernel.Disintegration.StandardBorel` and
  `CondDistrib`), but no nonlinear Euclidean `coarea` theorem was found by
  searching `Mathlib/{MeasureTheory,Analysis,Geometry}`. Thus the external
  theorem cannot be imported as if it were formalized infrastructure.

## Non-negotiable proof bridge

### Clean-stratum local defining-map lemma

There is a safe local reduction which avoids the invalid inference that the
full `m`-output map is a submersion on a rank-`r<m` stratum.  Let
`x ∈ S ⊂ F⁻¹(y)`, put `A=DF(x)`, let `P` be orthogonal projection onto
`range A`, and define

\[
 g_x(z)=P\bigl(F(z)-y\bigr):\mathbb R^d\to\operatorname{range} A .
\]

`Dg_x(x)=P A` is surjective, has `ker(PA)=ker A`, and is isometric to `A` on
its image. Consequently it has the same canonical normal space and the same
positive singular values, hence the same
\(J_r=\sqrt{\det((A|_{N_x})^*A|_{N_x})}\).  The trusted Lean module
[`P1ProjectedDerivativeRankChart.lean`](P1ProjectedDerivativeRankChart.lean)
checks these linear identities, including equality of the rectangular normal
Gram factor through the canonical codomain restriction, and supplies an IFT
chart for `g_x`.

`P1ProjectedFibreCompatibility.lean` separately formalizes the exact local
reverse implication that is needed before this projected chart can recognize
the original fibre. Its `ProjectedFibreCompatibilityOn` predicate proves
literal local fibre equality, and a local factorization through `g_x` proves
that predicate. The standard clean-fibre-to-compatibility argument and its
rank-drop counterexample are recorded in
[`O2ProjectedFibreEqualityBridge.md`](O2ProjectedFibreEqualityBridge.md).
Neither file upgrades that external clean-fibre argument to a Lean theorem.

### External clean normal-tube formula (the local analytic step)

The general theorem must use **two distinct frames for two distinct jobs**.
The total Borel Gram--Schmidt field in
`P1GeneralBorelOrthonormalNormalFrame.lean` makes the rank-dependent normal
space measurable. It is not differentiated. On every ordinary relatively
compact smooth chart of a clean stratum, choose instead a smooth orthonormal
normal frame and use the tubular-neighbourhood embedding. The latter exists
for every regular embedded Euclidean submanifold; see Theorem 3.56 of
[Gualtieri's notes](https://www.math.toronto.edu/mgualt/courses/MAT425F-2013/docs/1300-2012-notes.pdf).
This separation prevents an invalid claim that a merely Borel frame generates
a differentiable tube map.

More precisely, let `C` be a relatively compact coordinate cell in a clean
codimension-`r` stratum `S`, let `e_1(s),...,e_r(s)` be such a smooth normal
frame on an open neighbourhood of `C`, and put

\[
 \Phi(s,v)=s+\sum_{\ell=1}^r v_\ell e_\ell(s),\qquad
 A(s)v=DF(s)\sum_{\ell=1}^r v_\ell e_\ell(s).
\]

After shrinking the normal ball uniformly on the relatively compact cell,
the tubular theorem and ordinary Euclidean COV give an injective `C^2` map
and a positive Jacobian `j(s,v)` with `j(s,0)=1`, satisfying

\[
 dx=j(s,v)\,d\mathcal H^{d-r}(s)\,dv. \tag{T1}
\]

Because `F` is `C^3`, Taylor's theorem on that compact normal chart gives a
finite `L` for which

\[
 F(\Phi(s,v))-y=A(s)v+R(s,v),\qquad |R(s,v)|\le L|v|^2. \tag{T2}
\]

Here `A(s)` is injective: its kernel is the intersection of `N_sS` with
`ker DF(s)=T_sS`. In orthonormal source and derivative-range coordinates,
its determinant is exactly

\[
 J(s)=\sqrt{\det(A(s)^*A(s))},\qquad
 dv=\epsilon^r J(s)^{-1}\,dw
 \quad\text{when }w=A(s)v/\epsilon. \tag{T3}
\]

This is an ordinary square linear COV in `r` normal coordinates, not an
assertion that the rank-deficient full output map has an `m`-Jacobian. The
linear identity in (T3) is the part certified by
`P1CleanStratumLocalGeometry.lean`; the smooth-frame/tubular/COV package is
the cited external differential-geometric bridge.

For a bounded test `f`, an allocated tube with normal trace `b(s)` therefore
has the exact rescaled coordinate representation

\[
\begin{aligned}
 &\epsilon^{m-r}
 \int_{B\cap\Phi(C\times B_\rho)} f(x)\pi(x)K_\epsilon(F(x)-y)\,dx\\
 &= (2\pi)^{-m/2}\!\int_C\!\int
   1_B\!\bigl(\Phi(s,\epsilon A(s)^+w)\bigr)
   f\bigl(\Phi(s,\epsilon A(s)^+w)\bigr)
   \frac{\pi(\Phi(s,\epsilon A(s)^+w))j(s,\epsilon A(s)^+w)}{J(s)}\\
 &\hspace{7em}\cdot
   \exp\!\left(-\frac{|w+\epsilon^{-1}R(s,\epsilon A(s)^+w)|^2}{2}\right)
   1_{\{\epsilon A(s)^+w\in B_\rho\}}\,dw\,d\mathcal H^{d-r}(s).
 \tag{T4}
\end{aligned}
\]

The `T2` bound and a certified lower singular scale `a(s)` imply
`|A(s)^+ w| <= |w|/a(s)` and
`|epsilon^{-1}R(s,epsilon A(s)^+w)| <= epsilon L(s)|w|^2/a(s)^2`.
On a fixed chart this supplies dominated convergence; the `G_q` costs in the
P1 statement are precisely the countable-chart version of this domination.
Taking the normal-trace limit in (T4) yields

\[
 (2\pi)^{-m/2}\int_C\!b(s)f(s)\frac{\pi(s)}{J(s)}
       \left(\int_{\mathbb R^r}e^{-|w|^2/2}\,dw\right)
       d\mathcal H^{d-r}(s)
 = (2\pi)^{(r-m)/2}\int_C b(s)f(s)\frac{\pi(s)}{J(s)}d\mathcal H^{d-r}(s).
 \tag{T5}
\]

Thus (T5) gives both the correct rectangular coefficient and the precise
place where normal trace partition is needed before charts are reassembled.
It does **not** by itself establish a global countable atlas, cross-stratum
incidence control, or a literal low-level complement cover.

If `S` is genuinely clean at `x`—`S` is an embedded manifold,
`dim S=d-r`, `rank DF(x)=r`, and `S⊂F⁻¹(y)`—then `S⊂g_x⁻¹(0)`. Both sides
are embedded `d-r` submanifolds near `x`; the equal-dimension embedded
inclusion is locally open (equivalently apply invariance of domain in IFT
coordinates). After shrinking the neighbourhood,
\[
S\cap U=g_x^{-1}(0)\cap U . \tag{D}
\]
Thus ordinary rank-`r` coarea may be applied locally to `g_x`, not to the
rank-deficient full map. This is the correct route to the rectangular Gram
coefficient.  The equality (D) is an external differential-topology bridge
until its embedded-submanifold argument is formalized; the Lean projection
chart alone does **not** prove it.

#### Proof of the clean-fibre equality used in (D)

The word *clean* cannot be a decorative label here.  The precise local
argument is as follows.  At any `s ∈ S`, differentiating
`F|_S = y` gives

\[
  T_sS\subseteq\ker DF(s).
\]

At the base point both spaces have dimension `d-r`: the first by the stratum
hypothesis and the second by rank--nullity.  Hence

\[
  T_xS=\ker DF(x)=\ker Dg_x(x). \tag{D1}
\]

The submersion theorem applied to the **frozen** `g_x` makes
`M_x=g_x^{-1}(0)` an embedded `d-r` manifold near `x`.  The inclusion
`S -> M_x` has an injective derivative between spaces of the same finite
dimension (at `x`, (D1) identifies it; on the shrunk intersection this also
follows from the embedded inclusion), hence it is a local diffeomorphism.
The inverse-function theorem makes its image open in `M_x` near `x`; since
the inclusion is injective, shrinking both charts gives exactly (D).

This proof identifies the external hypotheses that must be carried into the
finished P1 manuscript: `S` must be an embedded clean **constant-rank cell**
and the projected range defining `g_x` is frozen at the base point.  It does
not assert that `F` itself has rank `r` off the fibre, nor that a single
projected residual works on a whole nonconstant-rank stratum.  Those stronger
claims would be false or require a separate stratification argument.

### Certified orthogonal normalization at a full-rank chart

On a full-rank defining map (g: \mathbb R^d\to\mathbb R^r), let
(K=\ker Dg(x)), (N=K^\perp), and let (P_K) be **orthogonal**
projection.  The local coordinate used in the proof must be


\[
 H_x(z)=\bigl(g(z),P_K(z-x)\bigr), \tag{E}
\]

not an IFT chart with an arbitrary complemented-kernel coordinate.  Its
derivative has the exact orthogonal blocks

\[
 DH_x(n+k)=\bigl(Dg(x)n,k\bigr),\qquad n\in N,\ k\in K. \tag{F}
\]

Consequently the normal block is the actual restriction
(Dg(x)|_N:N\to\mathbb R^r), which is a linear equivalence, and its
intrinsic Hausdorff scaling is

\[
 \mathcal H^r\bigl((Dg(x)|_N)(B)\bigr)
 = \sqrt{\det((Dg(x)|_N)^*Dg(x)|_N)}\;\operatorname{vol}_N(B). \tag{G}
\]

This is now a trusted Lean fact: `P1OrthogonalSubmersionProductChart.lean`
constructs (E), proves both block identities in (F), and
`P1FiniteDimensionalSubmersionNormal.lean` proves the derivative-preserving
normal equivalence and the linear Hausdorff identity (G).  Thus the pending
step is no longer a choice of normal frame or an unexplained determinant.
It is specifically the **nonlinear** assertion that this local coordinate
has the required differentiable inverse/Jacobian on a measurable chart,
followed by the Hausdorff-fibre coarea/disintegration formula and its
countable reassembly.  Neither Lean module asserts those latter claims.

1. On each fixed-rank clean stratum, use second countability, finitely many
   Borel pivot patterns, and the IFT to produce a **countable** local
   product-chart cover.  The rank-\(r\) normal restriction, rather than the
   possibly singular full output derivative, supplies the normal variables.
   `P1CountableLocalAtlasExtraction.lean` now proves precisely the Lindelöf
   extraction part for the full-rank Euclidean submersion case: the actual
   source domains of the orthogonally normalized IFT charts admit a countable
   subcover.  It does not prove fixed-rank Borel pivot domains, rank-deficient
   clean-fibre equality (D), or any quantitative tube control, so those
   stronger claims remain in this item.
2. Upgrade the pointwise rectangular Gram identity to the local Jacobian
   identity used by each chart, and formalize the Hausdorff fibre measure and
   local coarea statement on every full-rank defining map. A square ambient
   determinant is not, by itself, this step.
3. Partition chart overlaps measurably, prove that the coarea section maps
   form a kernel, establish \(0<q(y)<\infty\) on the required target window,
   and identify it with `condDistrib` by a `compProd` equality.
4. Apply the Gaussian likelihood only after that equality. The posterior
   mixture then has a real law-level object; bounded-Lipschitz convergence
   must be proved from tightness plus convergence of those kernels, not from
   a scalar evidence expansion.
5. Derive the noncompact, countable-atlas tail from tubular radius, Jacobian,
   overlap, and prior-weighted growth. Federer/Simon provide the local
   formula, **not** this uniform integrability statement. Therefore a
   summable envelope may be a conclusion, never an added premise.

   `P1SingleIntegralEnergyAtlasBridge.lean` now certifies the bookkeeping
   after this geometric input exists: a *single* nonnegative integrable field
   restricted to least-index allocated cells derives the chart mass series and
   its tail, while a literal residual-sublevel cover derives the actual
   complement likelihood decay. The local coarea bound remains a displayed
   analytic obligation; it is not manufactured by the certificate.

## Two scope traps that remain material

**Clean single codimension versus variable codimension.** Formula (C) uses
one fixed output dimension \(m\). The mixed witness has a rank-one sheet and
a rank-two isolated component. Its sheet must use \(J_1\), while its isolated
component uses \(J_2\); a single \(J_2=\sqrt{\det(DFDF^*)}\) vanishes on the
sheet. O2 therefore needs a measurable stratified family of local defining
submersions (and \(J_{r_\alpha}\) on stratum \(\alpha\)), followed by an actual
mixture-law reassembly. Ordinary fixed-\(m\) coarea does not prove that step.

**Local coarea versus escaped near-level mass.** Even a clean fibre does not
create a global residual gap. For

\[
 F(x,y)=e^{-x^2}y,
\]

\(F^{-1}(0)=\{y=0\}\) is a \(C^1\) regular codimension-one fibre, but
\(F(x,1)\to0\) as \(|x|\to\infty\) while those points stay distance one from
the fibre. Hence no fixed-radius tube complement has a positive residual
barrier. This is the concrete reason O2 cannot infer the requested atlas
tail or near-level-complement decay from coarea alone; the weighted geometry
must supply it.

This obstruction is Lean-checked in `P1EscapedNearLevelObstruction.lean`:
the zero fibre is exactly `y = 0`, its derivative on the fibre is the nonzero
vertical map (e^{-x^2}\,dy), and ((n,1)) has residual tending to zero
while remaining outside the fixed half-width strip. It proves failure of a
fixed-strip residual gap, not failure of posterior tightness under every
possible prior.

**Variable codimension reassembly.** Once actual local normal laws and a
single derived geometric budget exist, the correct state space is a countable
tagged normal-chart union plus a cemetery point. The abstract
`P1StratifiedTaggedPosteriorLaw.lean` proof derives bounded-Lipschitz test
convergence from local limits, the real numerator/evidence identities, and
the derived tail. It deliberately leaves two geometric hypotheses explicit:
the least-index allocation must admit its normal trace, and tubes from
different strata must have controlled overlap/incidence. This is the final
tube-union/law reassembly interface, not a proof of either geometric premise.

## Acceptance evidence for O2

O2 may be marked complete only when the repository contains, in addition to
trusted Lean checks, a theorem-level account of all five bridge items above,
including the stratified \(J_{r_\alpha}\) case and the escaped-mass test. The
sources above justify using coarea as an external analytic benchmark; they do
not establish the proposed nonproper countable-stratum posterior-law theorem
or its sharpness.
