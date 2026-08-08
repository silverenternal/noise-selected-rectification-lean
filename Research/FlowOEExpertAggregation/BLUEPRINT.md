# SBVC Counterexample-First Blueprint

This blueprint follows the PFR/Tao discipline: isolate atomic statements,
expose their dependencies, and do not promote a conjectural analytic bridge to
a theorem by hiding it in a definition.

## N0 finite minimal-memory classification (completed)

`MinimalPhaseMemory.lean` fixes the missing semantics rather than reusing the
old selector proxies.  A `VertexSystem` has two independent pieces of data:

1. an explicit stochastic kernel from history and admissible input to the next
   branch; and
2. an explicit update from history, input, and realized branch to the next
   history.

For every finite input continuation, `trajectoryLaw` is a genuine `PMF` on
branch-labelled trajectories.  Histories are continuation-equivalent exactly
when all those laws agree.  The quotient by that relation is finite whenever
the history type is finite.  Its minimality is proved in the partition order:
every continuation-sufficient encoding refines this quotient, while the
quotient itself is sufficient and its laws are well-defined.

Two exact lower-bound calibrations are proved:

- the cross has two continuation classes, explicitly equivalent to
  `CrossPhase`; constant phase-free memory fails, so one phase bit is necessary
  and sufficient;
- the Y-junction has three continuation classes while all three histories have
  the same current vertex.  Every sufficient encoder is injective, a `Bool`
  encoder is impossible, and any finite memory space has cardinality at least
  three.

This completes N0 but triggers its stop condition.  The abstract finite theorem
is a controlled-input trace-equivalence/minimal-quotient construction, already
within probabilistic automata and behavioural-equivalence theory.  It is a
useful project bridge and a formally checked singular-dynamics calibration, not
a new pure-mathematics classification.  N1 is therefore not unlocked by this
finite result alone: it would require a new analytic invariant produced by a
fast-switching limit rather than a renamed history state.

## N1 finite-horizon predictive entropy (completed calibration)

`FiniteHorizonPredictiveEntropy.lean` adds a lossy finite-horizon layer without
weakening the probability semantics:

- `BoundedContinuation Input H` contains precisely input paths of length at
  most `H`;
- `vertexFiniteHorizonModel` pushes the explicit vertex system to a single
  finite codomain `PMF (Fin H → Option Branch)`;
- `tvDistance` is the finite total-variation distance computed from genuine
  normalized PMF masses;
- `predictiveDistance` is the maximum TV distance over the finite query set and
  is proved nonnegative, symmetric, reflexive, and triangular;
- distance zero is equivalent to equality of every horizon law;
- every `> ε`-separated packing injects into any `ε`-sufficient memory, while
  every partition with within-cell diameter at most `ε` is sufficient;
- at `ε = 0` the lossy statement becomes exact horizon equivalence, and the
  intersection over all finite horizons is proved equal to the N0 continuation
  equivalence.

The counterexample-first gate is sharp.  `delayedSystem` has two histories with
identical laws through horizon one but different two-step laws: the first
output is the same, while the second reveals the hidden phase.  Therefore an
H=1 certificate cannot establish longer-horizon sufficiency.

The perturbed Cross calibration is genuinely stochastic.  Its east and north
histories both give positive probability to both branches, with laws
`(3/4,1/4)` and `(1/4,3/4)`.  Their TV distance is exactly `1/2`; constant memory
is sufficient at the inclusive threshold `ε=1/2` and impossible below it.
This is the requested nontrivial accuracy--memory tradeoff.

N1 also triggers its stop condition.  Approximate trace metrics, causal-state
minimality, and predictive rate-distortion already subsume the abstract finite
picture.  The new Lean artifact is a project contract and a clean calibration,
not pure-mathematics novelty.  N2 remains locked until an independently defined
vanishing-noise junction family produces a coordinate-free asymptotic invariant.

## Claim boundary

The original universal SBVC is refuted as an operator-free theorem target.  It is ill-posed
until each approximation procedure is fixed, and its phase-insensitive reading
is false if “fast switching” is required to depend only on a velocity law rather
than its temporal phase.  The M1 analytic sequences additionally show that the
three procedures need not even return the same kind of object: a zero-noise
limit may be a law, smoothing selects a projected field, and switching selects
a chronological trajectory.  A full-germ condition is not refuted, but M2 is
blocked until one explicit vertex operator and common comparison observable are
chosen.

## Definitions that must remain independent

- `P_bary`: metric projection of the barycentric velocity onto the contingent
  cone/branch union.
- `S_switch`: limit of trajectories driven by atomic velocities with an
  explicitly specified switching topology and phase convention.
- `S_noise`: law or deterministic limit of one named stochastic/penalized
  regularization; additive noise and Moreau--Yosida penalty are not aliases.
- `S_smooth`: limit along one declared class of smooth feasible-set
  approximations with convergence stronger than bare set convergence where
  needed.

Equality of these maps is a theorem obligation.  It must not be encoded as a
shared tie-breaker.

## Dependency graph

```text
C0 cross/cone projection nonuniqueness
 ├── C1 projection--mixing noncommutation
 └── C2 two smooth hyperbola germs induce incompatible tangent projections

Y0 same atomic law + different switching phase
 └── Y1 barycenter/Wasserstein observables are insufficient for S_switch

U0 cusp germs share first-order data
 └── U1 first-order tangent-link conditions are insufficient

M0 strict finite branch margin
 ├── M1 unique minimizing branch
 ├── M2 stability under controlled score perturbations
 └── M3 agreement of independently consistent selectors

M3 + full-germ persistence + unique fixed representative + anti-Zeno rank
 └── F0 finite/local canonical selection theorem

F0 + analytic realization of all hypotheses for independently defined procedures
 └── R0 local viable semiflow on a genuinely non-prox-regular branch atlas
```

`C*`, `Y0`, `U0`, and `M0--M3` are finite algebraic targets.  `Y1`, `U1`,
and `R0` are analytic/geometric targets and remain open.  `F0` is now a
Lean-verified finite/local theorem; it is not an analytic approximation-limit
theorem.

## Atomic Lean theorem tasks

| ID | Lean theorem | Status | Mathematical meaning |
|---|---|---|---|
| C0 | `cross_projection_is_not_unique` | Lean verified | Tangent projection can be multivalued at a cross |
| C0b | `positive_cone_union_has_two_metric_projections` | Lean verified | The obstruction persists for a union of pointed convex cones |
| C1 | `average_of_branchwise_viable_atoms_is_not_viable` | Lean verified | Relaxation and viability projection need not commute |
| C2 | `smooth_local_models_have_different_projected_velocities` | Lean verified | Smooth level sets `xy=±ε²` have base points tending to the cross but incompatible local tangent projections |
| Y0 | `equal_atomic_law_different_switching_phase`, `branch_locking_dynamics_retains_switching_phase` | Lean verified | Empirical velocity law does not determine the branch-locking dynamical endpoint |
| Y0b | `y_junction_has_three_distinct_phase_selections` | Lean verified | A three-way junction admits three first-hit outcomes |
| U0 | `cusp_germs_are_scaled_first_order_blowups`, `cusp_germs_share_singular_point_and_first_order_blowup` | Lean verified | The blow-up is algebraically tied to the cusp parameterization and coincides at the singularity |
| U0b | `cusp_germs_are_distinct_away_from_singularity` | Lean verified | The branch germs nevertheless separate |
| M1 | `strict_winner_is_the_unique_minimizer` | Lean verified | Strict score margin gives a unique branch |
| M3 | `independent_minimizing_selectors_agree_under_strict_margin` | Lean verified | Independent score-consistent selectors agree |
| M2 | `strict_margin_survives_controlled_score_perturbation` | Lean verified | The branch survives perturbations smaller than the margin |
| F0 | `finite_local_canonical_selection` | Lean verified | The three independent procedures terminate in boundedly many branch changes and select the same fixed branch under the exact finite hypotheses below |
| A0 | `star_graph_three_proxy_selection`, `cross_three_proxy_selection`, `y_junction_three_proxy_selection` | Lean verified discrete skeleton | Independently scored viscosity and smooth-set proxies agree with a phase-schedule switching proxy when all relative defects stay below the margin and the schedule is score-consistent |
| A0b | `strict_margin_and_full_germ_do_not_control_phase_bias` | Lean verified counterexample | On an explicit Y-junction, strict base margin and exact germ preservation coexist with a switching phase bias that selects a different branch |
| M1a | `symmetric_peano_zero_noise_limit_is_not_dirac` | Lean verified analytic sequence | Vanishing two-atom initial noise converges to two distinct extremal Peano trajectories rather than one deterministic selector |
| M1a-star | `star_radial_sequences_converge_to_junction` | Lean verified analytic sequence | Every finite-star ray sequence converges to the common junction while the ray label remains full-germ data |
| M1b | `hyperbola_base_points_converge_to_crossing`, `hyperbola_tangent_projections_are_incompatible`, `smooth_domain_projection_limits_disagree` | Lean verified analytic sequence | Two smooth domains converge to the same cross but their projected velocities have incompatible limits |
| M1c | `high_frequency_schedules_have_equal_atomic_laws`, `switching_mesh_vanishes_but_endpoint_limits_disagree`, `y_switching_mesh_vanishes_but_phase_limits_disagree` | Lean verified analytic sequence | On both cross and Y-junction, equal atomic laws and vanishing mesh do not erase chronological first-phase memory |
| M1d | `cusp_sequences_share_first_order_limit_but_not_germ` | Lean verified analytic sequence | Identical first-order blow-up limits coexist with distinct full cusp germs |
| M1 | `minimal_analytic_atlas_has_no_phase_free_canonical_limit` | Lean verified impossibility spine | Peano, smooth-cross, switching, and cusp sequences jointly refute an operator-free phase-insensitive canonical limit |
| N0 | `phaseClass_is_continuationSufficient`, `every_sufficient_encoding_refines_phase_memory` | Lean verified, prior-art subsumed | The finite continuation-law quotient exists and is the coarsest sufficient memory partition |
| N0-cross | `crossPhaseMemoryEquiv`, `cross_phase_free_memory_is_too_coarse` | Lean verified exact lower bound | Cross chronology needs exactly two memory classes, i.e. one phase bit |
| N0-Y | `yPhaseMemoryEquiv`, `current_branch_identity_is_too_coarse_on_y`, `y_one_bit_memory_is_insufficient` | Lean verified exact lower bound | Three histories at the same current junction need three distinct memory states |
| N1-metric | `tvDistance_eq_zero_iff`, `predictiveDistance_triangle`, `predictiveDistance_eq_zero_iff` | Lean verified | Fixed-horizon TV is a genuine predictive pseudometric |
| N1-entropy | `separated_packing_injects_into_sufficient_memory`, `diameter_partition_is_epsilon_sufficient` | Lean verified, prior-art subsumed | Packing and cover give lower/upper memory bounds |
| N1-horizon | `one_step_cannot_certify_two_step_sufficiency` | Lean verified counterexample | Equal one-step laws do not determine two-step laws |
| N1-noisy-cross | `noisy_cross_merges_at_half`, `noisy_cross_cannot_merge_below_half` | Lean verified sharp threshold | Non-Dirac phase histories merge exactly at TV tolerance `1/2` |

Validation on 2026-08-03: direct `lake env lean
Research/FlowOEExpertAggregation/SBVC.lean` and `lake env lean
Research/FlowOEExpertAggregation/MinimalPhaseMemory.lean` and `lake env lean
Research/FlowOEExpertAggregation/FiniteHorizonPredictiveEntropy.lean` exited zero.  Every printed theorem
is free of `sorryAx`; the two finite switching theorems use no axioms, while
real-number theorems report only Mathlib/Lean's standard `propext`,
`Classical.choice`, and `Quot.sound`.  The dedicated command `lake build
Research.FlowOEExpertAggregation.SBVC` completed successfully.

The M1 results use ordinary real topology and explicit derivative/trajectory
formulas.  They formalize convergence of deterministic supports, base points,
projected velocities, meshes, and embedded endpoints.  They do not formalize
Brownian weak convergence, Mosco convergence, or a general ODE existence
theorem.

## Minimal counterexample atlas

| Geometry | Barycentric projection | Vanishing perturbation | Smooth approximation | Fast switching | Verdict |
|---|---|---|---|---|---|
| Cross (two axes) | two minimizers for `(1,1)` | additive zero noise may select a law; deterministic penalty requires a separately declared operator | at `(ε,ε)` on `xy=ε²`, projection onto the anti-diagonal tangent is zero; at `(ε,-ε)` on `xy=-ε²`, projection onto the diagonal tangent is `(1,1)` | same two-atom frequencies, opposite first phase select opposite absorbing axes | local fields disagree; full trajectory-limit theorem pending |
| Y-junction | may tie on two or three rays depending on field | symmetric noise can yield a law rather than one branch | asymmetric junction smoothing can privilege a branch; analytic realization pending | three cyclic phase shifts give three first-hit branches | disagree/noncanonical |
| Union of positive coordinate cones | two minimizers for `(1,1)` | sign of perturbation flips the winner | same local score issue as cross | average of viable atomic axes is outside the union | mixing/projection do not commute |
| Inward cusp pair `(t², ±t³)` | first-order blow-up is shared | higher-order/noise asymmetry can distinguish germs; analytic limit pending | smoothing depends on second-order germ | first branch entry can persist | tangent link alone insufficient |

Claims about Brownian stochastic limits and general Mosco/smooth-domain limits
remain pending.  The explicit hyperbola family below is a genuine smooth-domain
sequence, but it proves nonuniqueness rather than a positive general theorem.

The parameterized M1 models strengthen this atlas: `analyticMesh n → 0`, both
hyperbola base-point sequences converge to the crossing, both switching meshes
vanish, and all displayed output limits are proved with `Filter.Tendsto`.
Only the Peano model is a vanishing random **initial** perturbation; Brownian
zero-noise remains a literature-level comparison rather than a Lean claim.

## Necessity witnesses

These are atomic failure witnesses, not logical-independence models satisfying
every other hypothesis.

| Missing condition | Lean witness | Decisive failure |
|---|---|---|
| Strict margin | `without_strict_margin_consistent_selectors_can_disagree` | Two independently consistent minimizers select opposite tied branches |
| Approximation consistency | `without_approximation_consistency_strict_winner_can_be_ignored` | A strict winner exists but an unconstrained selector ignores it |
| Anti-Zeno rank | `without_anti_zeno_switching_need_not_have_a_terminal_branch` | A two-state toggle has no fixed terminal branch |
| Full-germ preservation | `without_germ_preservation_same_entry_can_reach_different_fixed_branches` with `fork_steps_are_anti_zeno` | Two anti-Zeno procedures leave the same junction for different fixed branches |
| Unique fixed representative | `germ_preservation_without_unique_fixed_representative_does_not_select` | A coarse preserved germ labels two distinct fixed endpoints |
| Quantitative procedure consistency | `strict_margin_and_full_germ_do_not_control_phase_bias` | Each proxy can minimize its own effective objective while an uncontrolled switching-phase defect overwhelms the base margin |

## Lean-verified finite/local theorem

`LocalSelectionSystem Branch Germ` gives viscosity, smoothing, and switching
independent score errors, selectors, and transition maps.  Assume:

1. `margin > 0`, with one winner separated from every other base score by that
   margin;
2. every selector minimizes its own perturbed score, and each procedure's
   relative error oscillation is strictly below the margin;
3. every transition preserves the full germ label;
4. fixed branches with the same full germ have a unique representative, even
   across different procedures;
5. every non-fixed transition strictly decreases a natural-number rank.

Then each procedure reaches a fixed branch in at most the initial rank, and any
reachable fixed branches selected by any two procedures are equal.  The result
is falsifiable: scores, errors, selectors, transitions, germs, and ranks remain
independent fields rather than aliases of a shared tie-breaker.

The explicit star-graph layer instantiates this finite result with ray-index
germs, identity-on-ray continuation, two independent perturbed-energy
minimizers, and a first-hit switching schedule.  The cross and Y-junction are
the two- and three-ray instances.  This is a valid discrete proof skeleton, but
not yet an analytic theorem: no viscosity limit, smooth-set convergence, or
fast-switching trajectory convergence has been constructed.

## M1 decision and possible replacement

Let a singular neighborhood admit finitely many viable branch germs
`B = {b₁,…,bₙ}`.  For a state and driving law define independently justified
branch scores `q_i`.  Assume:

1. **strict margin:** one `b*` satisfies `q_* + δ ≤ q_i` for every other
   branch and some `δ > 0`;
2. **branch persistence:** the projected field on `b*` points into a unique
   continuation germ for a uniform time;
3. **commutation:** projecting the barycenter and relaxing projected atoms have
   the same branchwise velocity on `b*`;
4. **approximation consistency:** each named approximation changes relative
   branch scores by oscillation strictly below `δ`;
5. **anti-Zeno:** branch changes cannot accumulate before the local exit time.

Then all three named selectors choose `b*` locally at the finite comparison
layer.  M1 shows that this is not yet an analytic theorem because each analytic
procedure requires its own vertex data and may have a different codomain.  A
replacement theorem must first choose, for example, a Kirchhoff/flux-limited
network operator and a common law- or trajectory-valued observable, then derive
assumptions 2--5 rather than postulate a shared score.

The Y-junction phase-bias witness makes the next obligation sharper: strict
margin and full-germ persistence alone cannot yield the analytic theorem.  One
must derive a uniform relative-defect bound below the margin and prove that the
first-hit switching schedule minimizes the corresponding effective branch
functional.  If either statement fails for a genuine approximation sequence,
the analytic equivalence claim is refuted rather than merely unfinished.

## Falsification gates

- If the candidate assumptions imply uniform prox-regularity, retire novelty in
  favor of Hauswirth/Le-style theory.
- If graph/junction entropy literature already proves approximation equivalence
  under an equivalent germ condition, mark `prior_stronger`.
- If two branch-consistent approximations satisfying the proposed bounds still
  select differently, refute `R0` and retain only the counterexample
  classification.
- Do not advance to global Mosco/Wasserstein stability until `R0` is proved for
  an explicit non-prox-regular class.
- Do not start M2 merely by naming a "full-germ invariant".  M1 permits M2 only
  after an operator-specific vertex condition and common output space are fixed.
