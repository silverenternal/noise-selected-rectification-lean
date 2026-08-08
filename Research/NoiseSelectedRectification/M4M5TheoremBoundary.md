# M4/M5 theorem boundary

Status: mathematical-claim boundary, not a novelty assessment or a submission
decision.  This document states exactly what the present record supports for
the radial-twist example, what it does not support, and the smallest theorem a
manuscript may state without silently promoting a kernel estimate into a
zero-refresh or deterministic-flow result.

The authoritative theorem-level prior-art comparison remains
`THEOREM_LEVEL_PRIOR_ART_GATE.md`.  No additional external literature search
or novelty verification was performed for this boundary document.

For a one-page manuscript-facing claim ledger, use
[`SubmissionClaimLedger.md`](SubmissionClaimLedger.md). That ledger is a
navigation aid; this document remains the detailed quantifier and dependency
boundary.

## Fixed objects and quantifiers

Let `Point = R²`.  For fixed radial-twist parameter `kappa`, positive refresh
`0 < c < 1`, and preterminal horizon `0 <= T < 1`, let

\[
U_c=\sqrt{1-c}X+\sqrt c W,\qquad Y=T_\kappa(X),\qquad
Z_t=(1-t)U_c+tY,
\]

where `X,W` have the standard planar Gaussian law.  The field in every claim
below is the **full-branch** posterior quotient calibrated against
\(\mathbb E[Y-U_c\mid Z_t]\); it is not a one-inverse or core-only formula.
All time statements are restricted to `[0,T]` unless a different domain is
displayed explicitly.

## Certified proposition inventory and permitted wording

The following inventory deliberately separates a proved component from the
stronger theorem that it does **not** supply. “Lean-checked” concerns the
listed internal declarations only; “external” names an invoked theorem whose
hypotheses are documented separately.

| ID | Certified content | Permitted manuscript wording | Prohibited promotion |
| --- | --- | --- | --- |
| P1 | For fixed positive `c` and `T<1`, the full-branch quotient is calibrated on each physical slice; a jointly Borel selected version has finite quadratic action and satisfies the recorded weak equation. | “A fixed-positive-refresh preterminal selected conditional field has the stated calibration and action properties.” | A raw time-indexed `condExp` family is jointly measurable, or the field is canonical pointwise. |
| P2 | The documented application of AGS Theorem 8.2.1 gives a superposition/dynamic plan for the P1 field. | “Under the cited AGS superposition theorem, the fixed-positive-refresh curve admits a dynamic plan with an a.e. preterminal trace.” | Deterministic flow map, RLF, all-path endpoint, or a `t=1` conclusion. |
| P3 | Midpoint Tannery and selected actual-kernel bridge/tail estimates hold; the source-tail component is uniform on fixed preterminal strips. | “Specific branch-series and scalar kernel estimates needed by a future small-refresh argument are formalized.” | Convergence of the full quotient, moving laws, dynamic plans, or paths as `c -> 0`. |
| P4 | Fixed-refresh local derivative and divergence reductions, together with exact likelihood-derivative identities, are available at the stated locality level. | “The record isolates the derivative estimates still needed for a Gaussian RLF criterion.” | Global Gaussian Sobolev/divergence control, compression, or deterministic RLF. |
| P5 | A planar Gaussian endpoint-cost calibration and logical countermodel are certified. | “A finite-dimensional calibration shows why infinitesimal descent alone does not imply finite-step descent.” | Nonlinear generator, nonlinear dissipation, or Brenier-selection theorem. |

Thus P1--P2 can appear as a carefully delimited **supporting proposition** or
formalization appendix after the external-analysis bridge is stated. P3--P5
are proof inputs or calibration boundaries, not standalone novelty claims.
No pure-mathematics submission or journal-fit claim is licensed until the
post-M4 theorem-level audit in `THEOREM_LEVEL_PRIOR_ART_GATE.md` is rerun for
an exact final theorem statement.

## Established internal results

### M1--M3: positive-refresh preterminal transport

The Lean record establishes the following components.

1. On each fixed physical time slice, the explicit full-branch quotient is a
   version of the conditional barycentric velocity (the Bayes/Fubini
   calibration).
2. `JointConditionalVelocitySelection.lean` constructs
   \(g_{\kappa,c,T}(t,\omega)\) by evaluating the clipped explicit field at
   `(t, Z_t(omega))`.  It is continuous, hence jointly Borel and strongly
   measurable.  Its fixed-time slices equal the raw conditional-expectation
   representatives almost everywhere, and any two jointly strongly
   measurable fields with those slices agree modulo
   \(dt\vert_{[0,T]}\otimes\mathrm{sampleMeasure}\)-null sets.  It has the
   certified product-space quadratic action.
3. The moving laws `Law(Z_t)` are narrowly continuous and satisfy the stated
   compactly supported / separable `C¹` weak continuity equation with finite
   quadratic action.

Consequently, the **external** use of Ambrosio--Gigli--Savaré (2005), Theorem
8.2.1 documented in `RadialTwistDynamicPlanBoundary.md`, yields a dynamic
plan for each fixed `(kappa,c,T)`: almost every path is `AC²`, has the moving
law as each marginal, solves the calibrated ODE almost everywhere, and has a
trace at `T`.  The external theorem is not re-proved in Lean here.  This is a
dynamic plan, not a deterministic flow map.

### M4 inputs: actual-kernel control, not a field limit

The following are Lean-checked inputs toward a future `c -> 0` theorem.

* `RadialTwistPreterminalUniformKernelBridge.lean` compares the actual
  positive-refresh kernel on a bounded source-energy set with the
  zero-refresh doubled-variance kernel.  The comparison is compact-source;
  it is not an identity of whole posterior quotients.
* `RadialTwistPreterminalSourceTailKernel.lean` proves, for every `R >= 0`,
  the literal source-tail inequality
  \[
  \int_{\{\lVert x\rVert^2\ge R\}} K_{c,t}(x,z)\,d\gamma(x)
  \le [2\pi\,\sigma^2_{c,t}]^{-1}e^{-R/2}.
  \]
  It also partitions the whole source with the compact bridge without
  dropping a boundary contribution.  `RadialTwistPreterminalUniformSourceTail.lean`
  proves that this scalar actual-kernel tail tends to zero for
  `R(c)=2/c` uniformly on every fixed strip `0 <= t <= T < 1` and, because
  the proved majorant is target-free, uniformly over **all** targets `z`.
  The inverse variance is retained; this is not a terminal-uniform or
  quotient-level inference.  The same Lean module proves that the compact
  bridge multiplier at this radius is `2 exp(1/c) -> +infinity`.  Thus the
  literal tail estimate and compact bridge cannot simply be closed by this
  one adaptive radius; that is a certified limitation of the present
  two-scale route, not a nonexistence theorem for the desired limit.
* `RadialTwistMidpointSmallNoiseScalarMajorant.lean` proves the countable
  Tannery/majorant result for the specified midpoint phase series.  It does
  not cover arbitrary time, target, posterior denominator, or vector field.
* `RadialTwistPreterminalFullBranchQuotientGate.lean` gives the exact final
  algebraic gate for one full preterminal posterior-velocity limit.  It
  requires convergence of the retained vector numerator and scalar
  denominator, vanishing of the **complete** outside vector numerator and
  scalar denominator, and a positive retained limiting denominator.  Under
  exactly those hypotheses it yields convergence of the genuine full quotient
  and an eventual half-floor for its denominator.  The gate exposes the
  remaining analytic task; scalar source-tail mass alone does not establish
  its vector-outside or denominator assumptions.

### M5 inputs: local derivative information

`RadialTwistPosteriorFixedRefreshDerivativeLocality.lean` proves, for fixed
positive refresh and fixed preterminal time, that the `fderiv` selection of
the actual quotient is Borel, has an `L^infinity` (therefore `L²`) bound on
each closed Gaussian observation ball, and exists almost everywhere for both
Lebesgue and standard-Gaussian measure.  The local constants depend on the
ball.  This is a local Rademacher-style certificate, not a global Sobolev or
divergence estimate.  `RadialTwistPosteriorFixedRefreshDerivativeTail.lean`
adds the coordinate-trace divergence, its local `L^infinity/L²` bounds, and
the exact reduction from a future global derivative `L²` bound to Gaussian
`L¹` integrability of `div v-z·v`; that future derivative tail bound is still
not available.  `RadialTwistPosteriorKernelObservationDerivative.lean` now
proves the exact two coordinate derivatives of the real positive-variance
Gaussian likelihood and a locally dominated differentiation-under-the-actual
Gaussian-source-integral theorem in each observation coordinate.  Transporting
that theorem through the verified source representation gives explicit
coordinate derivatives of the actual posterior normalizing denominator.  The
retained `v⁻¹(z-m)_i K_v(m,z)` factor and the full contracted-centre growth
remain visible in the integrable majorant.  The same file also gives all four
scalar coordinate derivatives of the actual vector-numerator **integrand**;
the two diagonal formulae retain the otherwise easily missed derivative of
the explicit `-z` displacement.  Each numerator component in **each**
observation coordinate has been carried through locally dominated source
integration and the Bochner projection bridge to the actual numerator.  With
the two already-proved denominator derivatives, the exact scalar quotient
rule yields all four directional entries of the observation Jacobian of the
actual posterior velocity.  This is a pointwise fixed-positive-refresh
derivative result, not a global derivative bound: Gaussian tail control,
weak/symmetric derivative identification, divergence/compression estimates,
and the RLF hypotheses remain open.

`RadialTwistPosteriorObservationJacobian.lean` packages the four scalar
entries into two actual vector coordinate-line derivatives and one explicit
continuous-linear Jacobian candidate.  It obtains a full `HasFDerivAt`/
`fderiv` identification only under continuity at the point of both
partial-operator fields.  That condition is deliberately not inferred from
local Lipschitzness or a.e. differentiability.  A direct unconditional
parametric-integral proof would instead require an operator-valued
two-dimensional source derivative, a locally uniform Gaussian-integrable
operator-norm majorant, its measurability, and neighborhood `HasFDerivAt` for
the integrand; those are explicit remaining M5 sub-obligations.

## Minimal theorem currently supportable

The strongest safe theorem statement is the following **fixed-positive-refresh
preterminal superposition theorem**.

> For every fixed `(kappa,c,T)` with `0 < c < 1` and `0 <= T < 1`, there is
> a jointly Borel, product-a.e.-unique selected conditional velocity
> \(g_{\kappa,c,T}\) along `(t,Z_t)`.  Its slices are versions of
> \(\mathbb E[Y-U_c\mid Z_t]\), it has finite quadratic action, and the law
> curve of `Z_t` satisfies the documented weak continuity equation.  Subject
> to the explicitly cited product-to-all-test passage in AGS Theorem 8.2.1,
> there is a superposition (dynamic-plan) measure concentrated on `AC²`
> solutions with an almost-everywhere trace at the fixed preterminal endpoint
> `T`.

The word “selected” is essential.  The Lean implementation of the raw
time-indexed `condExp` family is not known to be jointly measurable.  The
mathematical statement uses the explicit selected version, which is unique in
the only product-a.e. sense needed for action and continuity-equation
arguments.

This theorem may be reported as a rigorously delimited formal/analytic
result.  It is **not** by itself a claim of a new theorem, a pure-mathematics
submission-ready contribution, or empirical evidence about molecular
generation.

## Results not established

### M4: zero-refresh and terminal passage

None of the following has been proved for the full calibrated quotient or its
dynamic plans.

* Convergence of the field as `c -> 0` in a named topology (pointwise a.e.,
  Gaussian `L^p`, moving-law action, distributional, or path-space).
* A common scalar **and vector** integrable envelope for the complete
  numerator/denominator over all posterior branches and the noncompact source
  tail.
* A positive lower bound for the complete posterior denominator in the
  endpoint scaling needed to control a quotient error.
* Uniform convergence of the full posterior quotient or a two-parameter
  proof separating `t <= 1-epsilon` from the terminal layer.  The scalar
  actual-kernel source-tail component is uniform on a fixed preterminal
  strip, but the required branch-complete vector and denominator estimates
  are not.  In particular, its adaptive radius has a compact-bridge cost
  `2 exp(1/c)` which diverges, so the current scalar tail plus compact bridge
  is not itself a common full-source majorant.
* Convergence, tightness, or identification of the AGS dynamic plans as
  `c -> 0`; in particular, no `t=1` trace and no zero-refresh path theorem.

`TwoParameterLimitOrderObstruction.lean` and
`RadialTwistTerminalAdvectedEnvelope.lean` are logical warnings against
shortcuts: iterated/corner limits and fixed-time decay do not by themselves
supply a joint terminal limit or a common integrable envelope.  They are not
counterexamples to the desired posterior theorem.

### M5: deterministic regular Lagrangian flow

The Ambrosio--Figalli criterion recorded in `RadialTwistRLFHypotheses.md` has
not been instantiated for this field.  In particular, the following remain
open on the same time cylinder and Gaussian reference measure:

* a global Gaussian `L^q` weak/symmetric derivative bound and identification
  of the local `fderiv` selection with that weak derivative;
* Gaussian divergence in the required space;
* the exponential integrability of the negative Gaussian divergence with the
  theorem's displayed exponent; and
* the induced-density/compression conclusion and agreement of an RLF with
  the M3 dynamic plan.

Therefore no present statement may call the result a deterministic RLF, an
`L^infinity`-compressed flow, a pointwise unique endpoint map, or a Brenier/
generator/nonlinear-semigroup selection theorem.

## Minimum closure needed for stronger claims

To state an M4 zero-refresh theorem, a proof must first choose its exact
topology and then establish all of the following for the **full** quotient:

1. branch-complete numerator and denominator convergence on a preterminal
   regime;
2. a uniform tail/majorant argument controlling both scalar and vector terms;
3. an explicit terminal-layer estimate rather than an interchange of the
   `c -> 0` and `t -> 1` limits; and
4. an advected error estimate sufficient to identify the limiting dynamic
   plan or paths.

To state an M5 deterministic-flow theorem, differentiate the full quotient
under its Gaussian integral, prove the global Gaussian weighted derivative
and divergence bounds, verify the negative-divergence exponential condition,
then invoke Ambrosio--Figalli with the exact exponents and compare the
resulting RLF to the M3 plan.  Local differentiability, linear growth, and
classical pointwise ODE existence are not substitutes.

## Certification boundary

The focal M2, M4-input, and M5-input Lean modules were independently checked
on 2026-08-04.  Their printed transitive axioms were only `propext`,
`Classical.choice`, and `Quot.sound`; no project axiom, `sorry`, or
conclusion-shaped assumption was used in those checked declarations.  This
certifies the internal Lean terms only.  It does not certify the external AGS
or Ambrosio--Figalli applications, theorem novelty, or submission suitability.
