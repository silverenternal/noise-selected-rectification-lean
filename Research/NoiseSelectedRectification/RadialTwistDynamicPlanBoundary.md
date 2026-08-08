# Dynamic-plan boundary for the radial conditional field

## Purpose

This document fixes the exact external-analysis boundary required by M3.  M1
now calibrates the full-branch positive-noise quotient on each physical time
slice, and M2 provides its unique (modulo product-null sets) clipped jointly
continuous preterminal conditional version.
M3 now also gives narrow continuity of the exact pushed-forward laws and
transfers the finite quadratic action to those moving laws. This document
still does **not**
assert a deterministic RLF, a terminal trace at `t=1`, or a jointly selected
version of the raw time-indexed `condExp` implementation.

Fix `0 < c < 1`, let `(X,W)` have the product planar Gaussian law, set

\[
U_c=\sqrt{1-c}\,X+\sqrt c\,W,\qquad
Y=T_\kappa(X),\qquad
Z_t=(1-t)U_c+tY,
\]

and let `rho_t = Law(Z_t)`.  Once M1 identifies the explicit full-branch
quotient with the conditional expectation, write

\[
v_c(t,z)=\mathbb E[Y-U_c\mid Z_t=z].
\]

The first manuscript may claim only the law-level conclusion below.  A
deterministic regular Lagrangian flow is a separate M5 upgrade.

## Internal statements to prove

For every `T < 1`, prove the following without selecting an inverse branch.

1. **Calibrated weak equation.** For each compactly supported `C¹` scalar test
   function `phi`, the map
   \(t\mapsto\int\phi\,d\rho_t\) is absolutely continuous and, for almost
   every `t in [0,T]`,
   \[
   \frac d{dt}\int\phi\,d\rho_t
     =\int \nabla\phi(z)\mathbin\cdot v_c(t,z)\,d\rho_t(z).
   \]
   The integrated identity for the larger bounded-`C¹` class with bounded
   continuous derivative is now Lean-checked on every compact preterminal
   strip in `PreterminalBorelWeakContinuity.lean`.  Its key fixed-time step is
   `NonlinearConditionalVelocityPairing.integral_rawPairing_eq_conditionalVelocityPairing`,
   which uses the bilinear conditional-expectation pull-out theorem; it is not
   an informal Bayes substitution. `PreterminalWeakTimeIntegrability.lean`
   records interval integrability of the scalar pairing both before and after
   calibrated transfer to the explicit field, and proves absolute continuity
   of every bounded-`C¹` law observable from that primitive. The remaining
   `CompactlySupportedC1Bridge.lean` further proves that every spatial
   compactly-supported Euclidean `C¹` test belongs to this class with both
   bounds derived from support. `SeparableTimeSpaceCompactC1Bridge.lean` now
   proves the genuinely time-dependent product rule for every explicit scalar
   `C¹` weight times such a spatial test, using the calibrated primitive and
   Lebesgue differentiation rather than a time-indexed conditional
   expectation. The remaining product-to-full-test analytic passage is not
   silently assumed: the checked 2005 AGS source performs exactly that
   `ζ(x)ψ(t)`-to-all-test extension in the proof of Theorem 8.2.1. It is kept
   as a cited external analysis step, rather than reintroduced as a Lean axiom.

2. **Finite action.** The same representative satisfies
   \[
   \int_0^T\!\int |v_c(t,z)|^2\,d\rho_t(z)\,dt<\infty.
   \]
   This is now Lean-checked in
   `PreterminalObservationLaw.setIntegral_observationLaw_action_le_time_budget`:
   the action is calibrated on Gaussian sample space and then transferred by
   the observation pushforward, so the reference measure is genuinely
   `dt d rho_t`. A compact-in-`z` Lipschitz bound is not a substitute.

3. **Narrow continuity.** `t ↦ rho_t` is narrowly continuous on `[0,T]`.
   This is now Lean-checked in
   `PreterminalObservationLaw.continuous_observationLaw` using the defining
   bounded-continuous test criterion and dominated convergence along each
   continuous Gaussian sample path.

The completed Lean deliverables are `PreterminalBorelWeakContinuity.lean` for
the nonlinear weak equation, `CalibratedPosteriorAction.lean` for the
calibrated sample action, and `PreterminalObservationLaw.lean` for narrow law
continuity and the final pushforward action bridge. They use the explicit
joint field rather than pretending that the raw fixed-time `condExp` terms
form a jointly measurable object.

## External theorem boundary

With the product-to-full-test passage fixed to the cited source, invoke the Euclidean
superposition principle in the form of Ambrosio--Gigli--Savaré, *Gradient
Flows in Metric Spaces and in the Space of Probability Measures* (2005
edition checked here), Theorem 8.2.1. The theorem requires a narrowly
continuous solution of its continuity equation (8.1.1) for a suitable Borel
field satisfying its `L^p`, `p>1`, condition (8.1.20). Before citing it, the
manuscript must contain this hypothesis table.

| Required item | NSR evidence that must be supplied |
| --- | --- |
| Borel vector field | `JointConditionalVelocityRepresentative.continuous_preterminalRepresentative` on `[0,T]×R²` |
| Narrowly continuous probability curve | `PreterminalObservationLaw.continuous_observationLaw` |
| Distributional continuity equation | `CompactlySupportedC1Bridge.compactlySupportedC1_weak_continuity_equation`, its absolute-continuity specialization, and `SeparableTimeSpaceCompactC1Bridge.separable_time_space_compactlySupportedC1_weak_continuity_equation`; the `ζ(x)ψ(t)`-to-all-test passage is cited to the proof of AGS (2005), Theorem 8.2.1, not silently formalized |
| Integrability with respect to `dt d rho_t` | `PreterminalObservationLaw.integrableOn_observationLaw_action` and `setIntegral_observationLaw_action_le_time_budget`; the quadratic action implies the required first-moment growth control on a finite interval |
| Euclidean state space | `Point = R²`, explicitly—not a quotient or map space |

### Instantiated external conclusion

Fix `kappa ∈ R`, `c > 0`, and `0 <= T < 1`.  Set
`rho_t = observationLaw kappa c t` and
`v_t(z) = preterminalRepresentative kappa c T (t,z)` on `[0,T]`.  The table
above supplies the `p = 2` version of AGS condition (8.1.20), not merely a
first-moment surrogate.  The product theorem supplies the required spatial-
temporal distributional identity through the cited product-to-all passage.
Therefore AGS Theorem 8.2.1 applies externally and yields the following
mathematical conclusion for this fixed positive refresh and preterminal strip:

> There is a probability measure `eta_(kappa,c,T)` on `R² × Gamma_T`, with
> `rho_t = (e_t)#eta_(kappa,c,T)` for every `t ∈ [0,T]`, concentrated on
> `AC²` curves satisfying `gamma_dot(t) = v_t(gamma(t))` for almost every
> time and `eta_(kappa,c,T)`-almost every curve.

This is an invocation of the cited external theorem, not a new Lean axiom or
a claim of a deterministic flow.  For `eta_(kappa,c,T)`-almost every such
curve, `AC²` plus the a.e. ODE identity gives the Bochner integral equation on
`[0,T]` by the ordinary fundamental theorem for absolutely continuous
Euclidean curves.  The compact-interval theorem
`FiniteActionPathEndpoint.terminal_trace_of_finite_quadratic_action_on_compact_interval`
then gives its trace at the actual endpoint `T`; it was added specifically so
this last step does not pretend the physical interval is `[0,1]`.

The invoked conclusion is a probability measure `eta_c` on the book's
initial-point/path space `R² × Gamma_T`, concentrated on absolutely continuous
curves `gamma` such that `(e_t)#eta_c=rho_t` and, for `eta_c`-a.e. curve,

\[
\dot\gamma(t)=v_c(t,\gamma(t))\quad\text{for a.e. }t\in(0,T).
\]

This produces a **dynamic plan**.  It does not produce a flow map, pointwise
uniqueness, compression estimate, or agreement with a selected classical ODE
solution.

## Completed preterminal endpoint statement and its exact limitation

For every fixed `kappa`, `c>0`, and `0<=T<1`, the AGS plan is concentrated on
curves with a trace in `R²` at `T`, and the compact-interval endpoint theorem
matches the action/integral-equation formulation of that conclusion.  The
quantifier is `eta_(kappa,c,T)`-almost every path.  This is a completed M3
preterminal endpoint statement, not a pointwise flow-map result.

For a fixed `T<1`, this remains a preterminal trace.  To reach `t=1`, one
additionally needs an integrable terminal action/envelope.  The terminal-spike and
two-parameter counterexamples in the NSR directory forbid inferring this from
pointwise bounds or fixed-`T` estimates.

## Non-negotiable exclusions

- Do not replace `rho_t` by a single smooth branch density.
- Do not identify the dynamic plan with a deterministic RLF before M5.
- Do not use a terminal fixed-`c` asymptotic in a fixed-time `c→0` argument.
- Do not treat a Lean `#print axioms` report as verification of the external
  superposition theorem; it verifies only the internal formal lemmas.

## Citation record

- L. Ambrosio, N. Gigli, G. Savaré, *Gradient Flows in Metric Spaces and in
  the Space of Probability Measures*, Birkhäuser, 2005, Theorem 8.2.1
  (probabilistic representation of continuity-equation solutions), with the
  required integrability stated in (8.1.20). The checked source is the
  [author-hosted edition](https://www2.stat.duke.edu/~sayan/ambrosio.pdf).

If a submission cites another edition, its theorem number and hypotheses must
be checked again. This boundary is deliberately bibliographic rather than an
added Lean axiom.
