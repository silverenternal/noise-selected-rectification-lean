# Actual Posterior Characteristic: Intended-Object Dependency Map

Status: C2 intended-object audit, 2026-08-04. This document records what the current Lean development proves about the
radial positive-noise posterior field and what is still required to construct its actual ODE flow. It does not add an
existence hypothesis, identify an arbitrary curve with a characteristic, or promote a fixed-centre limit.

## Intended object

For fixed `kappa` and `c > 0`, define the already formalized field

```text
v_c(t,z) = posteriorVelocity kappa c t z,       0 <= t < 1.
```

An **actual local posterior characteristic** from `z0` is a curve `X : [0,T] -> R^2`, with `T < 1`, satisfying

```text
X(t) = z0 + integral_0^t v_c(s, X(s)) ds        for every t in [0,T].
```

An **actual preterminal characteristic** satisfies this equation on every compact interval `[0,T] subset [0,1)`.
An **endpoint characteristic** additionally has an integrable advected velocity on `[0,1)` and a limit

```text
X(1-) = z0 + integral_0^1 v_c(s, X(s)) ds.
```

These three objects are distinct. Local Picard existence does not give continuation to `1`; continuation to every
`T<1` does not give an endpoint; an endpoint integral identity at `t=1` alone does not imply the ODE at intermediate
times.

## Exact current Lean inventory

| Required fact | Current declaration | What it actually supplies | Gate status |
|---|---|---|---|
| Full-branch finite-noise posterior field | `PosteriorVelocityBayesCalibration.posteriorVelocity_comp_observation_ae_eq_conditionalVelocity` | The quotient of the full Bochner numerator by the full real denominator is the actual conditional field `sampleMeasure`-a.e. at every fixed `c>0,t<1`; no joint-time exceptional-set transfer is included | `closed_fixed_time_M1_joint_transfer_M2_open` |
| Kernel variance is physical | `RadialTwistOUContractedMap.ouPosteriorVariance_pos` | Positive variance for `c>0`, `t<1` | `closed_pointwise` |
| Denominator is nonzero and finite | `posteriorDenominatorReal_pos`, `posteriorDenominator_lt_top` | For each fixed physical `(c,t,z)`, division is legitimate | `closed_pointwise` |
| Off-balance target-dependent denominator lower bound | `targetDependentDenominatorLower_toReal_le` | An actual controlled preimage and explicit local source box give a positive lower bound retaining its Gaussian decay in `z`; it is not a global floor | `closed_off_balance_atom` |
| Numerator exists | `posteriorNumeratorIntegrand_integrable` | Bochner integrability for each fixed physical `(c,t,z)` | `closed_pointwise` |
| Source-variable regularity | `posteriorNumeratorIntegrand_continuous` | Continuity in the integration variable `x` after `(c,t,z)` are fixed | `closed_but_not_ODE_regular` |
| Joint denominator regularity | `parameterizedPosteriorDenominator_continuousAt` | Joint `(c,t,z)` continuity on `c>0,t<1`, proved through the actual source integral | `closed_preterminal` |
| Joint numerator regularity | `continuousAt_posteriorNumerator_parameter` | Joint Bochner-numerator continuity on `c>0,t<1` with a local common Gaussian majorant | `closed_preterminal` |
| Compact denominator floor | `exists_uniform_positive_denominator_floor` | A genuine positive lower bound on every physical compact parameter cylinder | `closed_preterminal` |
| Compact numerator/denominator spatial bounds | the two `RadialTwistPosterior*CompactCylinder` modules | Uniform fixed-preterminal numerator norm and numerator/denominator spatial moduli | `closed_preterminal` |
| Actual compact velocity package | `exists_floor_actual_posteriorVelocity_bounds` | One actual denominator floor, velocity norm bound, and explicit spatial Lipschitz constant on each physical compact cylinder | `closed_preterminal` |
| Actual velocity parameter continuity | `parameterizedPosteriorVelocity_continuousOn_physical` | Joint continuity of the true quotient on `c>0,t<1` | `closed_preterminal` |
| Joint kernel measurability | `posteriorAdditiveKernel_measurable` | Measurability of the scalar kernel parameters before integration | `partial` |
| Full fixed-centre endpoint limit | `posteriorVelocity_tendsto_terminalBaseDrift_at_contractedCentre` | Convergence of `v_c(1-epsilon,G_(c,1-epsilon)(x0))` for one analytical centre curve | `closed_fixed_centre_only` |
| Actual terminal residual window and tube propagation | `exists_terminal_referenceResidual_window`, `actual_radial_terminal_tube_tracking` | A true final-time window with small reference residual and a uniform compact-horizon Grönwall bound for every actual segment, expressed through its one-time entry mismatch | `closed_propagation_entry_open` |
| Endpoint stability implication | `endpoint_tendsto_of_dominated_advected_velocity` and radial specialization | Convergence if trajectories, advected measurability, a common envelope, tracking, and endpoint integral equations are supplied | `closed_conditional` |
| Local ODE solution for `v_c` | `exists_actual_posterior_local_characteristic` | A genuine positive-time curve with `alpha(0)=z0` and the actual Picard integral equation at every time; `IsPicardLindelof` is constructed from the real quotient bounds | `closed_local` |
| Local restart solution for `v_c` | `exists_actual_posterior_local_restart_characteristic` | For every `0<=s<T<1`, a positive relative-time solution of the shifted actual field with explicit radius budget and derivative equation | `closed_local_restart` |
| ODE uniqueness inside one compact cylinder | `eqOn_of_actual_posterior_solutions_mem_closedBall` | Two actual solutions with the same initial value agree while both stay in the same ball; this is the interval-patching compatibility theorem, not a no-escape result | `closed_conditional_on_ball` |
| Grönwall no-escape radius | `norm_actual_posterior_characteristic_le_terminal_radius` | The uniform conditional-first-moment estimate implies one explicit finite ball for every actual solution on `[0,T]` | `closed_conditional_on_CM4` |
| Continuation on every `[0,T]`, `T<1` | `exists_actual_posterior_characteristic_on_compact_preterminal`, `exists_preterminalPosteriorCharacteristic`, `curve_integralEquation`, `eqOn_curve_preterminal` | Genuine segments are packaged into one canonical curve on `[0,1)`; every preterminal time satisfies the actual posterior integral equation and any two constructions agree | `closed_preterminal` |
| Endpoint integrability and limit | none | No bound for `v_c(t,X(t))` along an actual solution | `open` |

Pointwise finiteness is not local boundedness, and source-variable continuity is not continuity or Lipschitz regularity
in the state variable `z`. Therefore none of the closed pointwise rows directly instantiates an ODE existence theorem.

## The current promotion theorem is not an existence theorem

`RadialTwistCharacteristicEndpointPromotion.radialPosterior_characteristic_endpoint_tendsto` quantifies over an
arbitrary function

```text
trajectory : I -> R -> (R x R)
```

and assumes only the endpoint relation

```text
trajectory i 1 = trajectory i 0
  + integral_0^1 posteriorVelocity kappa (noise i) t (trajectory i t) dt.
```

It does **not** assume or prove the partial-time identity for every `s<1`, absolute continuity, a derivative equation,
an initial-value problem, existence, or uniqueness. This is appropriate for a reusable endpoint estimate, but the
quantified `trajectory` must not be described elsewhere as “the actual characteristic” until those missing properties
are proved independently.

There is a second intended-object distinction. The fixed-centre path is

```text
G_(c,t)(x0) = (1-t) sqrt(1-c) x0 + t T(x0),
```

whereas the stochastic observation is

```text
(1-t) (sqrt(1-c) x0 + sqrt(c) w) + t T(x0).
```

`G_(c,t)(x0)` is the centre of the conditional Gaussian kernel for a latent `x0`; it is not a proved solution of
`X'=v_c(t,X)`. At `t=0` it also omits the refresh coordinate `w`. A deterministic ODE may of course be started at the
point `sqrt(1-c)x0`, but neither the latent label nor the fixed-centre path is then automatically preserved by the
flow. The needed comparison is a tracking theorem, not definitional equality.

## Direct Picard--Lindelof instantiation audit

Mathlib's time-dependent interface is `IsPicardLindelof f t0 x0 a r L K`. On a compact preterminal interval it needs:

1. `LipschitzOnWith K (f t)` on a common closed state ball;
2. continuity in `t` for every state in that ball;
3. a common norm bound `||f t x|| <= L`; and
4. a radius/time budget preventing the constructed curve from leaving the ball.

`IsPicardLindelof.exists_eq_forall_mem_Icc_eq_picard` would then construct a curve satisfying the integral equation at
**every** time. The uniqueness theorem `ODE_solution_unique_of_mem_Icc_right` would apply after a common spatial
Lipschitz bound and continuity of both solutions are available.

For

```text
f t z = posteriorVelocity kappa c t z,
```

all four `IsPicardLindelof` fields are now assembled in
`RadialTwistPosteriorLocalCharacteristic.lean`.  The implementation uses the
actual joint velocity continuity, denominator floor, and compact-preterminal
velocity Lipschitz/norm estimates, chooses
`tau = min T ((R-||z0||)/(L+1))`, and proves the radius budget. In particular:

- the constants correctly degenerate as the cylinder approaches `c=0` or `t=1`, so they do not give endpoint control;
- the radius/time budget is positive but local; it does not itself continue the solution to an arbitrary prescribed `T`.

The local theorem therefore does not take `IsPicardLindelof` as a hypothesis:
it constructs it and then derives the Picard integral equation from the
resulting derivative plus FTC.  It closes local existence, not all of C2.

## Minimal analytic route to a genuine local solution

The exact next chain, with the newly closed prefix marked, is:

```text
uniform source majorants and spatial moduli on [0,T] x compact-z, T<1 [closed]
  -> parameter-dependent dominated continuity of D_c(t,z) and N_c(t,z) [closed]
  -> positive minimum of D_c on each compact cylinder [closed]
  -> joint continuity and spatial local Lipschitzness of v_c=N_c/D_c [closed]
  -> common compact-cylinder norm and Lipschitz bounds [closed]
  -> IsPicardLindelof instantiated with the actual posteriorVelocity [closed]
  -> local existence and the every-time integral equation [closed].
```

This route is feasible because on every `t <= T < 1`, the variance has the fixed lower bound
`c(1-T)^2`, Gaussian derivatives have integrable polynomial-Gaussian majorants, the source is Gaussian, and the radial
twist preserves Euclidean radius. None of those observations should be replaced by a bare appeal to smooth Gaussian
convolution: the formal proof must expose the uniform majorants for the vector numerator as well as the denominator.

Suggested physical modules, in dependency order:

1. `RadialTwistPosteriorParameterRegularity.lean`: joint continuity and first spatial derivatives of the full
   denominator and numerator on `c>0, t<1`;
2. `RadialTwistPosteriorCompactCylinder.lean`: positive denominator minimum, bounded quotient, and a spatial
   `LipschitzOnWith` constant on `[0,T] x closedBall z0 R`;
3. `RadialTwistPosteriorLocalCharacteristic.lean`: an actual `IsPicardLindelof` instance and a locally unique curve
   satisfying `ODE.picard` for every time in its interval.

The entire local-existence chain is now closed.  Uniqueness can be exported
from the same spatial Lipschitz parent when needed, but the next substantive
analytic task is global preterminal continuation rather than another local
wrapper.

## What remains after local existence

Local smoothness does not settle the endpoint. Two further gates are independent.

### Preterminal continuation

To obtain one curve on all of `[0,1)`, prove either:

- a linear-growth estimate `||v_c(t,z)|| <= A_T + B_T ||z||` on every `[0,T]`, followed by Gronwall and continuation;
  or
- a coercive Lyapunov estimate that prevents finite-time escape on `[0,T]`.

Compact-cylinder Picard constants alone cannot be patched unless the solution is shown to remain in a finite ball.
The existing polynomial completeness counterexample correctly forbids
inferring this from weighted divergence or Gaussian invariance.
`RadialTwistPosteriorVelocityGrowth.lean` reduces linear velocity growth to
`E[||X|| | Z_t=z] <= A_T + B_T ||z||`. The first attempted proof split was
itself false: `RadialTwistCM4CoverObstruction.lean` proves that a fixed
off-balance gap and a target-dependent balance strip do not cover the full
time-observation space.

The corrected argument is now closed. It selects a fresh phase preimage at the
actual time, derives a quadratic source-radius budget, builds and radially
factors a genuine denominator, estimates the exhaustive numerator, and uses a
dimensionless relative-gap condition. The relative and fixed-gap regions form
a target-independent cover, and
`RadialTwistCM4UniformConditionalMoment.lean` proves one compact-uniform pair
`A_T,B_T` for all `c` in the declared compact box, `t<=T<1`, and `z`.
`RadialTwistPosteriorCharacteristicGronwall.lean` consequently gives one
finite no-escape ball for every already-constructed segment.

The compact-preterminal continuation work is now closed.
`RadialTwistPosteriorMaximalContinuation.lean` defines the set of times reached
by genuine derivative-form posterior ODE segments and derives their integral
equation. The common Grönwall ball and compact field bound give one endpoint
time modulus; compact-ball uniqueness makes segments compatible on overlaps.
Running maxima reduce arbitrary convergent extendable-time sequences to the
monotone case, whose Cauchy endpoint limit produces a genuine limiting segment.
Thus the extendable-time set is closed. Actual restart Picard plus a
right-derivative-safe append makes every `s<T` strictly extendable. The
supremum theorem now exports one genuine curve on every `[0,T]`, `T<1`, without
assuming either gate.

This does not close the terminal endpoint. Constants may degenerate as
`T -> 1`. `RadialTwistTerminalTubeTracking.lean` now derives a genuine final
residual window from the fixed-centre theorem and propagates every actual
segment through it using the true quotient Lipschitz constant and Grönwall.
Its independent smooth counterexample proves that fixed-centre decay cannot
control the accumulated entry error. More strongly,
`entryMismatch_tendsto_zero_iff_terminal_eq` proves that, once both curves
have endpoint limits, vanishing entry mismatch is equivalent to the endpoint
equality sought by promotion. It is therefore circular to make entry-mismatch
decay a parent. The next analytic work is a common integrable
advected-velocity envelope (or a distinct noncircular global comparison), not
another compact-preterminal existence or tracking argument.

### Endpoint closure

To define `X(1-)` and use `EndpointODEStability.lean`, prove

```text
integral_0^1 ||v_c(t,X_c(t))|| dt < infinity
```

or a stronger common envelope needed for the `c -> 0` limit. The current tube
theorem supplies Grönwall propagation once the characteristic enters a final
window. It deliberately does not try to prove entry-mismatch decay: that
would already encode endpoint equality. The remaining terminal statement is a
common L1 envelope (or independently constructed global comparison) uniform
as `c -> 0`.

## Classical-flow versus regular-Lagrangian-flow boundary

A regular-Lagrangian-flow route could avoid all-point classical completeness, but it requires a different complete
package: joint Borel measurability, Gaussian `L^p` control of the field, appropriate weak spatial derivatives and
Gaussian divergence, compression, and representative independence. The current conditional-expectation and
fixed-centre results do not instantiate those conditions. A continuity equation alone can support a superposition of
almost-everywhere integral curves, but it does not identify a unique deterministic endpoint map.

The project should choose the intended claim explicitly:

- use the classical route for the radial smooth finite-dimensional witness and pointwise source statements;
- use the RLF route for a Gaussian-a.e. generator domain;
- do not combine existence from one route with uniqueness or endpoint semantics from the other without a proved
  equivalence theorem.

## C2 decision

A genuine local actual-posterior ODE theorem is now exported, and the original
parameter-dependent regularity, compact-floor, off-balance quotient, and
radius-budgeted Picard blockages are closed.  C2 nevertheless remains open:
the balance-surface CM3 estimate is not yet available, so there is not yet a
single all-parameter linear-growth theorem with which to continue the local
curve through every compact preterminal interval or control its endpoint. The
following implications remain prohibited:

```text
fixed-centre posterior limit
  -/-> global preterminal existence of a posterior characteristic
  -/-> tracking by that global characteristic
  -/-> endpoint integral equation
  -/-> rectification endpoint map.
```

This boundary is consistent with the existing formal files: they now provide a
valid local intended trajectory and a conditional endpoint-stability atom, but
not yet the one global trajectory required to connect them.
