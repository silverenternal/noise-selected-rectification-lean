# O2 general `G_q` posterior-law proof: exact analytic contract

**Status: conditional analytic proof of the P1 target, pending formalization
of its listed geometric hypotheses.**  This is not a new Lean theorem and
does not convert the existing fixed-rank assembly interfaces into a
variable-codimension theorem.  Its purpose is narrower and necessary: it
shows exactly how one *geometric integral* yields the uniform countable tail
and literal complement estimate, without adding a `Summable` envelope.

## Precise geometric input

Let `F : R^d -> R^m` be `C^3`, let `F^{-1}(y)` be a countable clean fibre,
and use countably many relatively compact cells `C_i` on the strata.  Write
`r_i` for the normal rank, `r_* = min_i r_i`, and let

\[
 \Phi_i:C_i\times B_{\rho_i(s)}\to\mathbb R^d,
 \qquad F(\Phi_i(s,v))-y=A_i(s)v+R_i(s,v)
\]

be actual normal charts.  Here `A_i(s)` is injective on the normal space,
`J_i(s)=sqrt(det(A_i(s)^*A_i(s)))`, and

\[
 |R_i(s,v)|\le L_i(s)|v|^2,
 \qquad a_i(s)>0,\quad a_i(s)|v|\le |A_i(s)v|.
\]

The chart is normalized against the intrinsic base measure:
\(\Phi_i(s,0)=s\) and \(j_{\Phi_i}(s,0)=1\) for almost every base point,
where the base uses \(\mathcal H^{d-r_i}\) and the normal coordinates are
orthonormal. This is a theorem hypothesis, not notation. Without it the
local limit has coefficient \(\pi(s)j_{\Phi_i}(s,0)/J_i(s)\), not the
claimed \(\pi(s)/J_i(s)\).

The canonical choice is the smallest singular value, but a certified
measurable lower scale is enough and makes the theorem usable with a
conservative radial bound. Set `rho_eff=min(rho,a/(2(L+1)))`. The raw
chart/prior distortion is the real quantity

\[
 D_i(s)=\sup_{|v|\le\rho_{\rm eff}(s)}
 \frac{\pi(\Phi_i(s,v))j_{\Phi_i}(s,v)}{\pi(s)}.
\]

Use the safe distortion (D_i^\sharp=\max(1,D_i)) in the complexity
field. This is essential unless a Hausdorff-normal chart normalization has
already proved (j_{\Phi_i}(s,0)=1): the raw supremum otherwise need not
majorize the zero-normal coefficient. The overlap multiplicity is a literal
count, so (o_i(s)\ge1) on every live cell.

Choose a Borel allocation of the literal tube union.  It must have an
almost-everywhere normal trace on each cell, and cross-stratum tube
incidences must either be resolved by a common local model or have scaled
mass `o(epsilon^(r_*-m))`.  This is not cosmetic: without it, a least-index
indicator can alter a leading local coefficient.

For one explicit integer `q>=1`, first make the phrase “one geometric
integral” literal. The proof below uses the displayed powers through the
specific local-window and rescaled-remainder bounds; it does not use an
unproved dimension-only threshold. Any stronger dimension-dependent choice
would need its own quantitative lemma.
Let

\[
 \mathcal C=\bigsqcup_{i\in\mathbb N} C_i,
 \qquad
 \lambda(E)=\sum_i
 \mathcal H^{d-r_i}\bigl(\{s\in C_i:(i,s)\in E\}\bigr).
\]

This tagged direct sum is essential when the (r_i) vary: there is in
general no single ambient Hausdorff measure on the physical fibre that gives
all strata their correct dimensions.  The cells are disjoint in
\(\mathcal C\) even when their *physical tube images* overlap; the latter is
handled by the actual allocation/overlap factor before a local mass is
counted.  Define the one nonnegative Borel field (G_q) on
\(\mathcal C\) by

\[
 G_q(i,s)=\frac{\pi(s)}{J_i(s)}o_i(s)D_i^\sharp(s)
 \left[1+\rho_{{\rm eff},i}(s)^{-q}
 +\Bigl(\frac{L_i(s)+1}{a_i(s)}\Bigr)^q
 +\Bigl(\frac{L_i(s)+1}{a_i(s)^2}\Bigr)^q\right].
\]

The intrinsic P1 hypothesis is the single statement
\(\int_{\mathcal C}G_q\,d\lambda<\infty\).  Its restricted, nonnegative
**actual geometric masses** are then

\[
 M_i=\int_{\{i\}\times C_i}G_q\,d\lambda. \tag{1}
\]

Thus \(\sum_iM_i=\int_{\mathcal C}G_q\,d\lambda\) by countable
additivity/Tonelli, and `Summable M` is a consequence of (1), not a separate
atlas hypothesis.  This is also the source-space interpretation required by
`P1SingleIntegralEnergyAtlasBridge.lean`; it must not be replaced by a list
of unrelated cell integrals.

## Local normal-tube estimate

For `|v|<=rho_eff`, the quadratic bound gives

\[
 |F(\Phi_i(s,v))-y|\ge\tfrac12a_i(s)|v|. \tag{2}
\]

Use orthonormal coordinates on the normal space and on `range A_i(s)`, and
put `w=A_i(s)v/epsilon`.  The exact Euclidean Jacobian is
`dv=epsilon^(r_i)J_i(s)^(-1)dw`.  From the true distortion definition and
(2), every bounded test `|f|<=1` has the local bound

\[
 \epsilon^{m-r_*}|N_{\epsilon,i}(f)|
 \le C_{m,r_i}\epsilon^{r_i-r_*}
 \int_{C_i}\frac{\pi(s)D_i^\sharp(s)}{J_i(s)},d\mathcal H^{d-r_i}(s)
 \le C_m M_i, \tag{3}
\]

for `0<epsilon<=1`.  The first inequality is simply the integral of
`exp(-|w|^2/8)` over `R^(r_i)` after extending the truncated normal window;
the second uses the literal `1` in (1), `D_i^sharp >= 1`, and `o_i >= 1`.
Overlap is paid by `o_i` before the allocation, never by a later envelope.

The same calculation with a Lipschitz test gives an `O(epsilon/a_i)` error.
After anisotropic rescaling, the Taylor error is

\[
 \frac{|R_i(s,\epsilon A_i(s)^+w)|}{\epsilon}
 \le \epsilon\frac{L_i(s)}{a_i(s)^2}|w|^2. \tag{4}
\]

The third and fourth costs in (1) are exactly the physical-window and
rescaled-DCT quantities that make these errors uniformly integrable.  They
are not implied by `J_i` in codimension at least two.

## Countable tail without an assumed envelope

Equation (3) immediately gives, for every enumeration of the allocated
cells,

\[
 \sup_{0<\epsilon\le1}
 \epsilon^{m-r_*}\sum_{i>N}|N_{\epsilon,i}(f)|
 \le C_m\sum_{i>N}M_i\longrightarrow0. \tag{5}
\]

This is the required `N`-then-`epsilon` uniform integrability statement.
It is not obtained by naming a sequence `chartEnvelopeMass` and assuming it
summable: `M_i` is the restriction of the one displayed integral (1), whose
integrand consists only of prior, normal Gram, chart, overlap, radius and
Taylor geometry.

### Certified countable-tail core

`P1GqIntrinsicCellTail.lean` now formalizes exactly this measure-theoretic
implication for literal pairwise-disjoint allocated cells. It defines
`M_i` as the set integral of one integrable geometric field, proves the
countable `HasSum`, derives `Summable M`, proves
`tsum_i M_(i+N) -> 0`, and proves the uniform likelihood-tail conclusion
when a nonnegative local contribution has a stated pointwise bound
`contribution_(epsilon,i) <= C M_i`. Thus neither theorem takes a branchwise
`Summable` datum as input. The file intentionally does **not** claim that
general clean-fibre charts supply that field, that allocation boundaries have
normal traces, or that cross-stratum tubes satisfy the required incidence
estimate; those remain geometric O2 obligations below. Its final adapter
does feed the derived majorant into the existing countable
variable-codimension branch posterior theorem and proves total-variation
convergence of those normalized branch weights. This is not yet an ambient
stratified normal-law theorem: it has no physical tube-union trace or
cross-stratum rescaled-coordinate construction.

`P1CertifiedPhysicalAtlasTheorem.lean` now records the narrowed theorem class
that can be cited without reassembling the imported APIs by hand.  Given a
single-integral atlas certificate, a normalized finite-noise posterior
kernel, a literal physical tube allocation, a total tube-or-cemetery
transport, a base trace partition, local chart limits, denominator
calibration, and the declared limit-law formula, it proves:

1. the pushed finite-noise laws are actual probability measures;
2. they converge in bounded-Lipschitz test topology;
3. the chart masses are summable as restrictions of the one `G_q` field;
4. the chart tail vanishes.

It also separately bundles the certificate-derived chart-tail and literal
outside-likelihood decay.  This is the correct current narrowed P1 theorem:
it removes branchwise summability, proxy complement mass, and postulated
posterior-law identities, but it still assumes that the nonlinear geometry
has already supplied the certified atlas and trace data.
For static atlas classes, the same module now derives the literal
least-index physical allocation directly from the atlas certificate via
`staticAtlasPhysicalTubeAllocation`, and exports
`certifiedStaticAtlas_posteriorLaw_package`.  Thus the narrowed theorem no
longer needs a caller to duplicate the atlas as a second allocation object
unless the physical cells genuinely depend on epsilon.

The static-atlas denominator calibration has also been narrowed.  The theorem
`certifiedStaticAtlas_denominator_tendsto_of_constant_reassembly` proves that
the evidence limit follows from the actual countable numerator reassembly
for the constant-one observable.  This removes a disconnected denominator
assumption only when the constant-one observable has its own local chart
limits, allocated domination, cemetery decay, base integrability, and trace
coefficient identities.  The remaining O2 obligation is therefore to derive
those constant-observable inputs from the same nonlinear clean-fibre geometry,
and then to prove positivity/nonvanishing of the resulting denominator.
The stronger static entry point
`certifiedStaticAtlas_posteriorLaw_package_of_constant_reassembly` packages
that conclusion with strict positivity of the constant-one base integral; it
therefore removes both separate denominator convergence and separate
nonzero-denominator inputs in the static-atlas theorem class.
The same denominator step is also available as a standalone citation target:
`certifiedStaticAtlas_denominator_calibration_package` returns exactly the
evidence convergence/nonzero pair, without bundling the whole posterior-law
conclusion.
For future nonlinear fibre instantiations, the preferred positivity gate is
the support-mass version:
`constantBaseCoefficient_integral_pos_of_support`,
`certifiedStaticAtlas_denominator_calibration_package_of_constant_support`,
and `certifiedStaticAtlas_posteriorLaw_package_of_constant_support`.  These
replace the scalar premise `0 < ∫ baseCoefficient 1` by the more checkable
conditions that the limiting constant-one base coefficient is a.e.
nonnegative and has positive support measure.
The live-set entry point is now even closer to the geometric O2 obligation:
`constantBaseCoefficient_support_pos_of_live_set`,
`constantBaseCoefficient_integral_pos_of_live_set`, and
`certifiedStaticAtlas_denominator_calibration_package_of_constant_live_set`
derive the same denominator calibration after one exhibits a
positive-measure live base region contained in the constant-one coefficient
support.  Thus a future nonlinear clean-fibre theorem should prove
nonnegative constant-one coefficients and construct such a live selected
base region; it should not add positive support measure as an unexplained
scalar assumption.
`certifiedStaticAtlas_posteriorLaw_package_of_constant_live_set` carries this
all the way to the full static posterior-law package, so the preferred O2
entry point is now: prove local/test reassembly, prove nonnegative
constant-one coefficient, and exhibit a live selected base region.
The same support-mass route now has a quotient-ready denominator margin:
`certifiedStaticAtlas_evidence_eventually_half_of_constant_support` proves
that the actual finite-noise evidence is eventually bounded below by half of
the limiting constant-one coefficient integral, and hence is eventually
positive.  Later numerator/quotient estimates can therefore cite an explicit
small-noise floor instead of re-proving denominator convergence each time.
The live-set version
`certifiedStaticAtlas_evidence_eventually_half_of_constant_live_set` removes
the remaining direct support-mass input for this floor.
The actual normalized-observable quotient gate is also now available:
`P1ActualPosteriorAssembly.normalizedObservable_error_bound_eventually` gives
the generic eventual quotient-error estimate, and
`certifiedStaticAtlas_normalizedObservable_error_bound_eventually_of_constant_support`
specializes it to the support-mass static atlas setting.  The remaining
analytic work is to supply real numerator and denominator remainders from
the nonlinear geometry; the denominator floor itself is no longer an
independent O2 assumption.
The numerator side now has its own actual-reassembly error bridge:
`P1ActualPosteriorAssembly.actualCountableHeadTail_error_bound_eventually`
proves that a finite-head local chart error, a shifted countable-tail bound,
and a literal complement bound imply an error estimate for the full actual
numerator.  Thus future O2 geometry can target three concrete remainder
families instead of a single opaque numerator-error hypothesis.
The stronger
`P1ActualPosteriorAssembly.actualCountableHeadTail_tsum_error_bound_eventually`
targets the full limiting numerator \(\sum_i\) directly: it adds the
deterministic limit-tail term to the finite-head local error, finite-noise
tail, and literal complement.  This is the preferred quantitative numerator
contract for the final P1 proof because no finite truncation is allowed to
stand in for the posterior-law limit.
The deterministic side of this contract is no longer a separate oracle:
`P1ActualPosteriorAssembly.limitTail_abs_le_majorant_tail` proves that a
summable norm majorant for the chart limits bounds the shifted limiting
tail, and `P1ActualPosteriorAssembly.tendsto_majorant_tail_zero` proves that
the corresponding majorant tail vanishes as the finite head grows.  Thus the
remaining O2 task is to derive the chart-limit majorant from the same
intrinsic `G_q` geometry, not to postulate a new limiting-tail estimate.
The composition theorem
`P1ActualPosteriorAssembly.actualCountableHeadTail_tsum_error_bound_eventually_of_limit_majorant`
is now the preferred call site: it consumes the summable chart-limit
majorant directly and produces the full-`tsum` numerator error bound with
finite-head local error, finite-noise shifted tail, majorant limiting tail,
and literal complement.  A final P1 proof should therefore expose a single
geometric majorant which controls both the finite-noise chart family and the
limiting coefficients.
The convergence form is now also explicit:
`P1ActualPosteriorAssembly.actualCountableNumerator_tendsto_of_head_tail_errors_majorant`
turns that preferred N-then-epsilon bound into actual full-numerator
convergence once the finite-head local errors, the selected actual
finite-noise tail, and the literal complement error all vanish.  This keeps
the final O2 proof obligation on the real geometry: construct those three
small-noise error families and the chart-limit majorant from the same
intrinsic `G_q` package.
The quotient-level endpoint is now available as well:
`P1ActualPosteriorAssembly.actualCountablePosteriorObservable_tendsto_of_head_tail_errors_majorant`
combines this numerator endpoint with an independently calibrated
denominator convergence/nonzero result.  This is the intended normalized
observable bridge for O2 when the proof is driven by explicit
head/tail/complement error families rather than by a global dominated
chart-series theorem.
`certifiedStaticAtlas_normalizedObservable_error_bound_eventually_of_constant_live_set`
is the geometric-entry version of this gate.
The convergence version is also exposed:
`P1ActualPosteriorAssembly.normalizedObservable_tendsto_of_eventual_error_bounds`
and
`certifiedStaticAtlas_normalizedObservable_tendsto_of_constant_support_error_bounds`
turn vanishing actual remainders into normalized-observable convergence.
`certifiedStaticAtlas_normalizedObservable_tendsto_of_constant_live_set_error_bounds`
is the preferred final O2 quotient endpoint: after local/test reassembly and
actual remainders are proved, only the live selected base region remains as
the positivity witness.
The inclusion of that region in the coefficient support also has a Lean
bridge now:
`constantBaseCoefficient_live_set_subset_support_of_pos`,
`constantBaseCoefficient_support_pos_of_positive_live_set`, and
`constantBaseCoefficient_integral_pos_of_positive_live_set` show that
pointwise strict positivity on the live region is enough.  Therefore the
geometric proof should produce an actual region where the limiting
constant-one coefficient is strictly positive, not a separate abstract
support argument.
The corresponding end-to-end wrappers are also available:
`certifiedStaticAtlas_denominator_calibration_package_of_constant_positive_live_set`,
`certifiedStaticAtlas_evidence_eventually_half_of_constant_positive_live_set`,
`certifiedStaticAtlas_normalizedObservable_error_bound_eventually_of_constant_positive_live_set`,
`certifiedStaticAtlas_normalizedObservable_tendsto_of_constant_positive_live_set_error_bounds`,
and `certifiedStaticAtlas_posteriorLaw_package_of_constant_positive_live_set`.
These are now the intended citation targets once the nonlinear geometry
supplies the strict-positive live region and the actual remainder estimates.
Thus the quotient algebra and denominator conditioning are now closed once
the geometry provides the remainders.

For each fixed cell, ordinary local COV and dominated convergence give

\[
 \epsilon^{m-r_*}N_{\epsilon,i}(f)\to
 \begin{cases}
 (2\pi)^{(r_*-m)/2}\int_{C_i}
       f(s)b_i(s)\pi(s)/J_i(s)\,d\mathcal H^{d-r_*}(s),&r_i=r_*,\\
 0,&r_i>r_*.
 \end{cases} \tag{6}
\]

The allocation trace `b_i` and the incidence condition are what make (6)
the local limit of the *allocated physical posterior*, rather than of an
overlapping coordinate integral.  The trace requirement is now exact: after
extending each `b_i` by zero, its nonnegative series has a.e. sum one on the
base stratum. `P1AllocationTracePartition.lean` proves that this identity
reassembles every integrable `pi/J`-weighted test coefficient; it is not an
informal appeal to a partition of unity. Equations (5)--(6), that exact
coefficient reassembly, and Tannery yield the full allocated-tube numerator
and denominator limits. In particular, higher normal ranks vanish as a
proved consequence of their `epsilon^(r_i-r_*)` factor.

## Literal near-level complement

Assume the actual low-level coverage

\[
 F^{-1}(B(y,\delta))\subset U,
\]

where `U` is the real allocated tube union.  Its complement then has
`|F(x)-y|>=delta`.  Since the prior is a probability density,

\[
 \epsilon^{m-r_*}W_\epsilon(U^c)
 \le (2\pi)^{-m/2}\epsilon^{-r_*}
       e^{-\delta^2/(2\epsilon^2)}\longrightarrow0. \tag{7}
\]

This is the missing noncompact complement argument.  It uses a literal
sublevel-set cover; coarea alone cannot imply it, as the escaped-near-level
example in `O2NonlinearCoareaDisintegrationProofBridge.md` shows.

If the leading coefficient `A_*>0`, (6)--(7) give
`epsilon^(m-r_*)Z_epsilon -> A_*`.  Dividing the full test numerator by this
independently positive denominator proves the unrescaled P1
bounded-Lipschitz conclusion.

## What this proves and what it still requires

This establishes that the strengthened P1 geometry, **if supplied by the
actual nonlinear clean fibre**, is sufficient for posterior-law convergence
and countable uniform control.  The remaining O2 proof obligations are
geometric rather than summability placeholders:

1. derive the rank-`r` local defining submersion and normal charts from a
   clean stratum (the projected-derivative bridge handles only its linear/IFT
   core);
2. prove the COV/Hausdorff coarea statement and chart-Jacobian bounds for
   those charts;
3. construct a countable allocation with normal traces and control genuine
   cross-stratum incidences;
4. verify the `G_q` integral and low-level coverage on a nontrivial general
   class, beyond the radial coordinate witness.

Until those four items are completed, this document is an auditable proof
contract, not a completed general theorem or a publication claim.
