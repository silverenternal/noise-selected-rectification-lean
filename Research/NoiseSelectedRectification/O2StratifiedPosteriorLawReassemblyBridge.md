# O2 stratified posterior-law reassembly bridge

Status: **precise design and formalization boundary, not a completed general
theorem.**  The mixed polynomial witness now proves a full law after literal
collapse of its physical complement in
`P1MixedCodimensionFullRescaledLaw.lean`.  This note states the additional
objects and estimates needed to promote that witness pattern to a countable,
variable-codimension clean fibre.  It deliberately does not replace them by
an abstract summable sequence.

## The correct law lives on a stratified rescaled space

Let \(F:\mathbb R^d\to\mathbb R^m\) be \(C^3\), let \(y\in\mathbb R^m\),
and suppose the relevant part of \(F^{-1}(y)\) has a countable clean
stratification.  Choose a countable collection of relatively compact **open
chart domains** \(C_i\subset S_{\alpha(i)}\), with rank/codimension \(r_i\),
and local normal parametrizations

\[
 \Phi_i:C_i\times B_{\rho_i}\longrightarrow\mathbb R^d,
 \qquad
 F(\Phi_i(s,v))-y=A_i(s)v+R_i(s,v),
\]

where \(A_i(s)=DF(s)|_{N_s}\) and
\(J_i(s)=\sqrt{\det(A_i(s)^*A_i(s))}>0\).  A local frame of
\(\operatorname{range} A_i(s)\) identifies \(A_i(s)v/\epsilon\) with an
element of \(\mathbb R^{r_i}\).  There is no globally meaningful common
normal Euclidean space when the \(r_i\) differ.

The law must therefore be stated on the Polish disjoint union

\[
 \mathcal E=\{\dagger\}\sqcup\bigsqcup_{i\in\mathbb N}
     \bigl(C_i\times\mathbb R^{r_i}\bigr),
\]

equipped with compatible complete bounded metrics on the open chart domains
and distance one between distinct summands. (An inherited Euclidean metric
on a nonclosed cell need not itself be complete.) For the actual normalized
posterior \(\mu_\epsilon\),
define the *total* measurable map \(T_\epsilon\) by the allocated normal
coordinates on the selected tube and by \(\dagger\) on its literal
complement.  The object to converge is
\(\rho_\epsilon=(T_\epsilon)_\#\mu_\epsilon\), not a collection of local
integrals called a posterior by definition.

Put \(r_* = \min_i r_i\).  Provided the conditions below hold, the candidate
limit is supported only on the \(r_i=r_*\) summands and has density

\[
 \frac{(2\pi)^{-m/2}}{\Lambda}
 \frac{\pi(s)}{J_i(s)}e^{-\lVert w\rVert^2/2}
 \,d\mathcal H^{d-r_*}(s)\,dw,
 \qquad
 \Lambda=(2\pi)^{(r_*-m)/2}
 \sum_{r_i=r_*}\int_{C_i}\frac{\pi(s)}{J_i(s)}d\mathcal H^{d-r_*}(s).
\]

Thus higher-codimension strata are not discarded syntactically: their
normalized mass has to be proved to vanish.  The formula also shows why the
coefficient is the rectangular normal Gram factor and not
\(\sqrt{\det(DFDF^*)}\), which is zero on a rank-deficient stratum.

## Exact hypotheses for the tube-union theorem

The following are the minimum hypotheses for a genuine bounded-Lipschitz
law statement.

1. **Local geometry.**  Each chart has a measurable/smooth local normal
   frame, a one-to-one normal tube, its real change-of-variables Jacobian,
   and an actual quadratic remainder bound.  The normal radius, smallest
   singular scale, and the distortion of \(\pi(\Phi_i)j_{\Phi_i}\) are the
   quantities in the strengthened O2 complexity integral, including the
   \(L/a^2\) rescaled-remainder cost. Its base variable is measured by the
   intrinsic \(\mathcal H^{d-r_i}\) measure and its normal coordinate is
   orthonormal, with `Phi_i(s,0)=s` and `j_{Phi_i}(s,0)=1` almost everywhere.
   If this Hausdorff normalization is unavailable, the theorem must carry
   `j_{Phi_i}(s,0)` in its leading coefficient rather than claim `pi/J`.

2. **Allocated normal trace, not merely a cover.**  Let \(U_i\) be the
   physical chart tubes and let \(B_i\subset U_i\) be a Borel, disjoint,
   literal allocation.  For every chart, the allocation indicator must have
   a normal trace
   \[
     1_{B_i}(\Phi_i(s,\epsilon A_i(s)^+w))\longrightarrow b_i(s)
   \]
   for \(\mathcal H^{d-r_i}\otimes dw\)-a.e. \((s,w)\).  Extend `b_i` by
   zero off \(C_i\).  The exact base-point identity must then be
   \[
     \sum_{i:\,r_i=r_\alpha}b_i(s)=1
     \quad\text{for }\mathcal H^{d-r_\alpha}\text{-a.e. }s\in S_\alpha.
   \]
   This—not merely the existence of individual traces—is what identifies the
   sum of chartwise leading coefficients with the single
   \(\pi/J\,d\mathcal H^{d-r_\alpha}\) measure of the stratum.  Least-index
   allocation is useful only after this trace fact is proved; without it its
   discontinuous boundary can duplicate, erase, or otherwise change a
   leading coefficient.

3. **Inter-stratum incidence control.**  If tubes from distinct strata meet
   at the \(\epsilon\)-scale, one must either resolve the incidence as an
   additional local normal model or prove that its allocated overlap has
   scaled likelihood mass \(o(\epsilon^{r_*-m})\).  Cleanliness of each
   individual stratum does not imply this.  This is the remaining
   tube-union issue hidden by a naive sum of local coarea formulae.

   There is one concrete route that can make this an *output* of the same
   geometric integral rather than a second tail axiom.  Write
   \(g_0=\pi J^{-1}oD^\sharp\) on the tagged atlas, and suppose the actual
   incidence region at noise \(\epsilon\) is covered by tubes based over
   \[
     A_\epsilon=\{(i,s):\rho_{\mathrm{eff},i}(s)\le c\epsilon\}.
   \]
   Because the displayed complexity field contains
   \(g_0\rho_{\mathrm{eff}}^{-q}\), it gives the literal estimate
   \[
     \int_{A_\epsilon}g_0\,d\lambda
       \le(c\epsilon)^q\int g_0\rho_{\mathrm{eff}}^{-q}\,d\lambda
       \le(c\epsilon)^q\int G_q\,d\lambda\longrightarrow0.\tag{I}
   \]
   Thus, once an actual restricted coarea bound sends the scaled physical
   overlap into the left-hand side of (I), cross-stratum incidence vanishes
   with no independently supplied `o(\epsilon^{r_*-m})` sequence.  The
   still-unproved geometric ingredient is the **radius-localization
   implication**—that any unresolved cross-stratum meeting really lies over
   `rho_eff <= c*epsilon`.  The proof must establish that implication from
   the physical atlas or else retain a resolved local model; it may not cite
   (I) as if it held for arbitrary overlaps.

4. **One derived global geometric integral.**  The local fields
   \(\pi,J^{-1},o,D,\rho_{\rm eff},a,L\) obey the displayed O2 condition
   (G) on the tagged direct sum \(\bigsqcup_i C_i\), equipped with the
   direct sum of the dimension-specific Hausdorff measures
   \(\sum_i\mathcal H^{d-r_i}\llcorner C_i\).  Its **single** integral
   defines \(M_i\ge0\) by restriction to tag \(i\); this is necessary
   because variable-rank strata have no common physical Hausdorff measure.
   Countable additivity of that tagged source measure—not a supplied branch
   majorant—then proves \(\sum_iM_i<\infty\).  Consequently, for every
   \(\|\varphi\|_\infty\le1\),
   the scaled local numerator has a bound by the same \(M_i\), including
   the factor \(\epsilon^{r_i-r_*}\) for higher ranks.  This is the
   conclusion needed for Tannery; `Summable M` is never an independent
   premise.

5. **Literal complement and evidence.**  A low-residual sublevel cover by
   the allocated tubes, combined with the actual energy-gap estimate,
   proves
   \[
   \epsilon^{m-r_*}W_\epsilon(U^c)\to0,
   \qquad
   \epsilon^{m-r_*}Z_\epsilon\to\Lambda\in(0,\infty).
   \]
   This is the step that sends the real complement to \(\dagger\).  It is
   not permissible to assert complement mass decay from local coarea alone;
   the escaping example in `O2NonlinearCoareaDisintegrationProofBridge.md`
   rules that out.

## Result and proof order

For every bounded Lipschitz \(\varphi:\mathcal E\to\mathbb R\), local
anisotropic COV/DCT, the allocation-trace condition, and the derived
\(M_i\) give the chartwise limits.  The base-point trace partition first
collapses the minimum-rank chart coefficients to the stated stratum measure;
only then may countable dominated convergence sum them.  The literal
complement estimate controls the cemetery term; and the evidence limit
normalizes the result.  The conclusion is

\[
\int\varphi\,d\rho_\epsilon\longrightarrow\int\varphi\,d\rho.
\tag{BL}
\]

Since \(\mathcal E\) is Polish with the specified bounded metric, (BL) is
bounded-Lipschitz (equivalently narrow) convergence of the actual posterior
laws.  A claim written as a numerical \(d_{BL}\to0\) should cite the
standard metrization theorem for probability measures on that exact space;
it must not be inferred from a single observable or a tangential marginal.

This rescaled statement is not silently interchangeable with the unrescaled
ambient P1 conclusion.  To recover the latter one needs a separate
de-rescaling lemma for
\(\Phi_i(s,\epsilon A_i(s)^+w)\): the maps depend on \(\epsilon\), so the
ordinary continuous-mapping theorem does not apply verbatim.  The required
lemma follows only after the same derived tail controls the \(w\)-tails and
the tubular maps converge uniformly on finite chart heads.  It must be
recorded in any general theorem proof rather than treated as notation.

## What the Lean tree already supplies, and what it does not

* `P1MixedCodimensionFullRescaledLaw.lean` is the model for a valid total
  map and a genuine finite-noise law: it builds the normalized ambient
  posterior as a `withDensity` probability measure, proves its collapse map
  measurable, pushes the measure forward, and identifies every pushed-forward
  test integral with the literal sheet-plus-cemetery integral.  It then proves
  convergence for every bounded continuous test in this explicit witness.
* `P1AllocationTracePartition.lean` now formalizes the formerly missing
  base-coefficient identity: a Borel, nonnegative trace family whose a.e.
  pointwise series has sum one reassembles every integrable coefficient
  exactly. `P1DisjointBaseCellTrace.lean` and
  `P1PhysicalBaseTraceAdapter.lean` further derive that family from literal
  Borel allocated cells, or canonically from any measurable atlas with an
  a.e. base cover. In particular, the public tagged-law adapter no longer
  accepts named `Prop` placeholders such as `allocationNormalTrace`; its
  trace-partitioned form derives the chart-limit series from that concrete
  identity. What remains is the genuinely geometric assertion that the
  epsilon-dependent *normal-tube* allocation has this base-cell trace and
  that inter-stratum incidences are negligible or resolved.
  `P1SaturatedTubeTrace.lean` discharges the normal-trace part in the
  controlled case of an injective single tube chart whose physical cell is
  saturated over a base allocation; it deliberately says nothing about
  intersections between independently parametrized chart images.
* `P1ActualPosteriorAssembly.lean` already formalizes exact scalar
  reassembly, countable dominated convergence, denominator normalization,
  and transfer of literal complement mass to every bounded observable.
* `P1IntrinsicEnergyAtlasCertificate.lean` derives an allocated-tail and
  physical complement bound from a fixed-codimension geometric certificate;
  `P1CountablePosteriorLaw.lean` then upgrades an already-derived majorant
  to a branch total-variation statement.
* `P1StratifiedActualPosteriorLaw.lean` closes a separate, previously hidden
  finite-law interface. It constructs the actual normalized ambient
  `withDensity` posterior, maps it through a total measurable
  tube-or-cemetery transport, and derives the countable tube numerator plus
  literal complement from pairwise-disjoint Borel physical cells. Its final
  adapter accepts the concrete `BaseTracePartition` and does **not** ask the
  caller to postulate either the pushed-law quotient identity or a scalar
  `ActualCountableReassembly`. The corresponding `fullNumerator` in the
  generic BL reassembly API is now correctly indexed by the test function;
  a test-independent numerator would make the purported law theorem usable
  only in a degenerate situation.

These modules cannot yet instantiate the theorem above from a general clean
map. Their normal
coordinate type has one fixed dimension `q`; their current derivative-linked
adapter assumes full output submersion; and none derives the normal-trace
limit or a cross-stratum incidence estimate from a physical nonlinear atlas.
Adding a new abstract `Summable`-based law lemma would therefore not close O2
and would conceal the missing geometry.

The next genuine Lean module must instead define a
`StratifiedAllocatedNormalAtlas` with finite-rank-indexed normal spaces,
the total map `T_epsilon`, a physical derivation of the now-concrete trace
partition, cross-stratum incidence estimates, and the *derived* chart budget
from (G). Only after those definitions exist are the existing actual
reassembly theorems reusable without weakening the claim.
