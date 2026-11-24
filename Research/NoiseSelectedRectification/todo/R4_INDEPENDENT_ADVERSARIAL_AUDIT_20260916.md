# R4 independent adversarial audit (fallback lead)

Date: 2026-09-16

Status: **analytic record re-checked on paper; no Lean code exists for the
moving-parameter relative-moment atom; per-module verdict `gap`; overall
verdict `needs-major-work`.**

This audit is required by item 4 of the one-week admission rule in
`15_one_week_q2_submission_delivery_standard_20260915.md`, recorded in
`00_05_GATE_AUDIT2_20260915_2115.md`. The blueprint under audit is
`R4_NEXT_ADMISSIBLE_PROOF_ATOM_20260915.md`; the analytic record under audit
is `R4_NONCOMPACT_LAMBDA_RELATIVE_MOMENT_EVIDENCE_20260915.md`; the
previous independent audit of that record is
`R4_NONCOMPACT_LAMBDA_RELATIVE_MOMENT_INDEPENDENT_AUDIT_20260915.md`.

Audit scope: the nine `R4*.lean` files in
`Research/NoiseSelectedRectification/` (the full `R4*` set listed by
`ls R4*.lean | sort`). The audit is read-only: no Lean file was modified.

## Per-module verdict

| # | Lean file | Verdict | One-line note |
|---|---|---|---|
| 1 | `R4BranchAdaptedCanonicalGeometryAtom.lean` | clean | pointwise nearest-contact geometry and its scaling are proved; hypotheses match the document. |
| 2 | `R4BranchAdaptedTwoContactGaussianEnvelopeAtom.lean` | clean | pointwise `nearestGaussianEnvelope` dominates each contact profile and is bounded by their sum; no missing lemma. |
| 3 | `R4BranchAdaptedTwoContactGaussianIntegrabilityAtom.lean` | clean | integrability of the two-contact sum and (by `Integrable.mono'`) of the nearest-contact envelope is exact and ties to `gaussianProfile_left/right_le_*`. |
| 4 | `R4BranchAdaptedTwoContactGaussianExactMassAtom.lean` | clean | uses `integral_gaussian` for the literal profile, `integral_sub_right_eq_self` for the translation, additivity for the sum; Mathlib chain is correct. |
| 5 | `R4BranchAdaptedNearestGaussianEnvelopeMassBoundsAtom.lean` | clean | the two-sided envelope integral bound is exactly the composition of integrability, pointwise domination, and `integral_mono`; the literal constant `2 * sqrt(pi/(1/(2 sigma^2)))` is present and not silently relaxed. |
| 6 | `R4BranchAdaptedNearestContactWeightAtom.lean` | clean | pointwise evaluation of the branch-adapted weight and the majorant inequality against `M * (g_0 + g_l)` are proved; hypotheses `rho(0), rho(delta l) in [0,M]` are stated. |
| 7 | `R4BranchAdaptedWeightedGaussianMassBoundsAtom.lean` | clean | integrability of `weightedNearestGaussianEnvelope`, the upper integral bound, and the absolute set-integral bound follow from the majorant; measurability of the branch selector is handled. |
| 8 | `R4BranchAdaptedWeightedGaussianProbabilityBridge.lean` | clean | fixed-scale normalization uses the lower contact-value floor `mu > 0` to bound the denominator away from zero; the probability conclusion is correct at fixed `sigma`. |
| 9 | `R4CoalescingContactLeanAtoms.lean` | clean | exact real-power algebra for `criticalScale`, `left_width_identity`, `right_width_identity`, including the `(m,n)=(2,4)` project instance; no missing lemma. |

All nine modules register in `scripts/NSRTrustedBoundary.lean` (lines 3-11
for imports, lines 792-800 for the file list, lines 1179-1209 for the
public declarations). The transitive axiom closure for each file is
restricted to `propext`, `Classical.choice`, `Quot.sound` per the
`#print axioms` calls inside each module. No `sorry` / `axiom` / `opaque`
is present in any R4-prefixed file.

## Gap between the blueprint and the Lean tree

The blueprint `R4_NEXT_ADMISSIBLE_PROOF_ATOM_20260915.md` and its
underlying analytic record `R4_NONCOMPACT_LAMBDA_RELATIVE_MOMENT_EVIDENCE_20260915.md`
declare a finite, globally-`alpha`-Holder relative-moment lemma:

```
h_lambda(y) = exp(-y^(2m) (y-lambda)^(2n) / 2),
H(lambda)   = integral_R h_lambda(y) dy,
M_alpha(lambda) = integral_R |y|^alpha h_lambda(y) dy,

M_alpha(lambda) <= B_(m,n,alpha) (1+|lambda|)^alpha H(lambda)       (MR)
```

and the two consequences

```
|E_(epsilon,delta lambda)(R) / (delta rho(0) H(lambda)) - 1|
  <= theta_(epsilon,lambda)                                        (Erel)

d_TV(P_(epsilon,lambda), Pi_lambda)
  <= theta_(epsilon,lambda) / (1 - theta_(epsilon,lambda))          (TVrel)
```

with `theta = A_alpha B_(m,n,alpha) delta^alpha (1+|lambda|)^alpha / rho(0)`,
uniformly in real `lambda` for every `0 < alpha <= 1`.

`grep -rE "h_lambda|hLambda|polyKernel|M_alpha" Research/NoiseSelectedRectification/*.lean`
returns no hits. There is no Lean atom that formalises either `h_lambda`,
`H(lambda)`, `M_alpha(lambda)`, the literal relative-moment bound `(MR)`,
the relative evidence bound `(Erel)`, or the TV bound `(TVrel)`.

In particular the following Lean identifiers are **not present** anywhere
in the research tree and are needed for the closed chain promised by the
blueprint to be honest:

| Identifier | Purpose | Most likely Mathlib closure |
|---|---|---|
| `VPSP.R4NoncompactLambdaKernel.h_lambda` | `def h_lambda (m n : Nat) (lambda y : R) : R := Real.exp (-(y^(2*m)) * (y-lambda)^(2*n) / 2)`; define the literal two-contact kernel. | `Mathlib.Analysis.SpecialFunctions.Pow.Real`, `Real.rpow_def`, ring/norm-cast on `Nat`. |
| `VPSP.R4NoncompactLambdaKernel.H` | `def H (m n lambda) := \int y, h_lambda m n lambda y`; the total mass. | `MeasureTheory.integral`, the measurability/exponentiability of `Real.exp`. |
| `VPSP.R4NoncompactLambdaKernel.M_alpha` | `def M_alpha (m n alpha lambda) := \int y, |y|^alpha * h_lambda m n lambda y`; the moment integral. | same as `H` plus `abs` measurability. |
| `VPSP.R4NoncompactLambdaKernel.integrable_h_lambda` | absolute integrability of `h_lambda` (polynomial-exponential tail bound on both half-lines). | `integrable_exp_neg_mul_sq` plus a `MeasureTheory.Integrable.mono'` argument and an explicit polynomial-exponential majorant. |
| `VPSP.R4NoncompactLambdaKernel.integrable_M_alpha` | integrability of the `alpha`-moment against `h_lambda` for `0 < alpha <= 1`. | `integrable_h_lambda` plus the pointwise polynomial-exponential bound on `|y|^alpha h_lambda`. |
| `VPSP.R4NoncompactLambdaKernel.even_in_lambda` | exact reflection `H(-lambda) = H(lambda)`, `M_alpha(-lambda) = M_alpha(lambda)`. | change-of-variable `y -> -y` plus translation invariance of `volume`. |
| `VPSP.R4NoncompactLambdaKernel.H_lowerBound_large_lambda` | for `lambda = L >= 2`, `H(L) >= 2 * exp(-(3/2)^(2n)/2) * L^(-n/m)` from the zero-contact interval `y = L^(-n/m) u, |u|<=1`. | lower bound by restriction of the integral to the explicit interval plus bound on `y^(2m) |y-L|^(2n)` on that interval. |
| `VPSP.R4NoncompactLambdaKernel.tail_polynomial_exp_bound` | for `y > 2L`, `|y-L| >= |y|/2`; for `y < -2L`, `|y-L| >= |y|`. Hence `h_L(y) <= exp(-c_n |y|^(2p))` on both tails with `c_n = 2^(-2n-1)`. | `abs_sub` plus the absolute-value inequalities; final bound by `Real.exp_le_exp` and `div_le_div`. |
| `VPSP.R4NoncompactLambdaKernel.relativeMomentBound (MR)` | the literal finite lemma. | combines the previous six identifiers plus the explicit finite constants `K_(m,n,alpha)`, `S_(m,n,alpha)`, `C_(m,n,alpha)`, `b_(m,n)`, `B_(m,n,alpha)`; the supremum finiteness on `[0,infty)` follows from a continuous-vanishing-at-infinity argument (`Real.continuousAt`, `Real.tendsto_exp_neg_rpow`). |
| `VPSP.R4NoncompactLambdaRelativeEvidence.relativeEvidenceBound (Erel)` | `abs(E_R/(delta rho(0) H(lambda)) - 1) <= theta`. | uses Holder continuity + `(MR)`; `d_TV` is the literal L1/2 convention. |
| `VPSP.R4NoncompactLambdaRelativeEvidence.relativeTVBound (TVrel)` | `d_TV(P_(eps,lambda), Pi_lambda) <= theta/(1-theta)` when `theta < 1`. | `MeasureTheory.l1_dist` plus the actual-normalizer lower bound `A >= (1-theta) C`; no substitution of the target normalizer for the actual one. |
| `VPSP.R4NoncompactLambdaRelativeEvidence.path_convergence_GC` | `delta (1+|lambda|) -> 0` gives both `(Erel) -> 0` and `(TVrel) -> 0`. | combines the previous two with `Real.rpow_inv_natCast_pow`, `Real.rpow_add`, and `pow_alpha (delta+|tau|)`. |

Closures that are likely to need **new** Mathlib material beyond the
current checkout:

* `Real.rpow_inv_natCast_pow` already used in
  `R4CoalescingContactLeanAtoms.criticalScale_pow_eq` (Mathlib present).
* `Real.continuousAt`, `Real.tendsto_exp_neg_rpow`, `Real.rpow_mul`,
  `Real.rpow_add` already used in the same file (Mathlib present).
* `MeasureTheory.MeasureTheory.Integrable.comp_sub_right` (Mathlib
  present).
* `integral_sub_right_eq_self` (Mathlib present).
* `Real.mul_rpow`, `Real.rpow_le_rpow` (Mathlib present).

There is no missing Mathlib lemma, only missing Lean atoms. The closure
chain above is achievable inside the current Mathlib pin. It is recorded
as `blocked_on_lean_atom:<name>` (not `blocked_on_mathlib_lemma`) for each
of the twelve identifiers.

## Missing hypothesis / Lean identifier audit

Each of the nine Lean modules states its hypotheses explicitly. The
following public declarations of these modules carry all required
assumptions and need no additional hypothesis:

* `abs_sub_nearestContact`, `twoContactDistance_scale`,
  `abs_scaled_sub_scaled_nearestContact`,
  `scaled_nearestContact_eq_zero_or_tau` (canonical geometry).
* `nearestContactWeight_eq_zero`, `nearestContactWeight_eq_second`,
  `nearestContactWeight_nonneg_and_le`,
  `weighted_nearestGaussianEnvelope_le_twoContactMajorant`
  (branch weight).
* `gaussianProfile_left_le_nearestGaussianEnvelope`,
  `gaussianProfile_right_le_nearestGaussianEnvelope`,
  `nearestGaussianEnvelope_eq_left_or_right`,
  `nearestGaussianEnvelope_le_twoContactSum`,
  `twoContactSum_le_two_mul_nearestGaussianEnvelope`
  (envelope inequalities).
* `integrable_gaussianProfile`, `integrable_gaussianProfile_sub`,
  `integrable_twoContactGaussianSum`,
  `integrable_nearestGaussianEnvelope`,
  `nearestGaussianEnvelope_le_integrable_majorant`
  (envelope integrability).
* `integral_gaussianProfile`, `integral_gaussianProfile_sub`,
  `integral_twoContactGaussianSum` (envelope masses).
* `gaussianProfile_mass_le_integral_nearestGaussianEnvelope`,
  `integral_nearestGaussianEnvelope_le_twoContactGaussianSum_mass`,
  `nearestGaussianEnvelope_integral_bounds` (envelope mass bounds).
* `integrable_weightedNearestGaussianEnvelope`,
  `integral_weightedNearestGaussianEnvelope_le`,
  `abs_setIntegral_weightedNearestGaussianEnvelope_le`
  (weighted integrability and bounds).
* `normalized_weightedNearestGaussianEnvelope_probability`
  (fixed-scale normalization).
* `criticalScale_pow_eq`, `exponent_left_width`, `left_width_identity`,
  `exponent_right_width`, `right_width_identity`,
  `project_2_4_critical_scale_pow`, `project_2_4_left_width`,
  `project_2_4_right_width` (power algebra).

No hypothesis is missing from any **public** statement. The Lean chain
ends at a fixed-scale normalized law; it deliberately does **not** reach
the moving-scale `(Erel)/(TVrel)/(GC)` consequences declared by the
blueprint. This is not a hypothesis gap inside the existing modules; it
is an entirely missing block of atoms.

## Cross-check against the previous independent audit

`R4_NONCOMPACT_LAMBDA_RELATIVE_MOMENT_INDEPENDENT_AUDIT_20260915.md`
already passes the analytic record on paper: it confirms the reflection
`lambda -> -lambda` (without exchanging `m,n`), the two-tail
polynomial-exponential bound, the root-zero lower bound with the correct
order `L^(-n/m)`, the suppression of `L^(n/m-alpha) exp(-c_n L)` on
`[2,infty)`, the Holder / `(MR)` chain for `(Erel)`, and the actual-
normalizer floor for `(TVrel)`. That audit also records the fixed-
`tau = 1` counterexample with the Gaussian prior and the `m=n=1` kernel.

This re-audit confirms the previous one on paper. It does **not** upgrade
that conclusion because no Lean module formalises `(MR)`, `(Erel)`,
`(TVrel)`, or `(GC)`, and the blueprint explicitly demands Lean evidence
before manuscript integration. The analytic record is still
`priority_unverified`; the existing fixed-scale R4 modules are correctly
typed and registered.

## Overall verdict

**`needs-major-work`.** The R4 fallback lead's fixed-scale atoms are
clean and registered. The moving-parameter relative-moment atom that the
blueprint proposes as the next admissible Lean proof node has no Lean
implementation; the entire `(MR) -> (Erel) -> (TVrel) -> (GC)` chain is
still paper evidence only. Until those twelve Lean identifiers are added,
the blueprint cannot be promoted past `analytic record recorded;
independently unverified; not integrated; priority_unverified`. A
subsequent audit must rerun after the Lean atoms are added and registered
in `scripts/NSRTrustedBoundary.lean`, after which
`bash scripts/check_nsr_trusted_boundary.sh` must exit `0`.

## Per-module verdict table

| Module | Verdict |
|---|---|
| `R4BranchAdaptedCanonicalGeometryAtom.lean` | clean |
| `R4BranchAdaptedNearestContactWeightAtom.lean` | clean |
| `R4BranchAdaptedNearestGaussianEnvelopeMassBoundsAtom.lean` | clean |
| `R4BranchAdaptedTwoContactGaussianEnvelopeAtom.lean` | clean |
| `R4BranchAdaptedTwoContactGaussianExactMassAtom.lean` | clean |
| `R4BranchAdaptedTwoContactGaussianIntegrabilityAtom.lean` | clean |
| `R4BranchAdaptedWeightedGaussianMassBoundsAtom.lean` | clean |
| `R4BranchAdaptedWeightedGaussianProbabilityBridge.lean` | clean |
| `R4CoalescingContactLeanAtoms.lean` | clean |

| Missing identifier | Verdict |
|---|---|
| `VPSP.R4NoncompactLambdaKernel.h_lambda` | gap |
| `VPSP.R4NoncompactLambdaKernel.H` | gap |
| `VPSP.R4NoncompactLambdaKernel.M_alpha` | gap |
| `VPSP.R4NoncompactLambdaKernel.integrable_h_lambda` | gap |
| `VPSP.R4NoncompactLambdaKernel.integrable_M_alpha` | gap |
| `VPSP.R4NoncompactLambdaKernel.even_in_lambda` | gap |
| `VPSP.R4NoncompactLambdaKernel.H_lowerBound_large_lambda` | gap |
| `VPSP.R4NoncompactLambdaKernel.tail_polynomial_exp_bound` | gap |
| `VPSP.R4NoncompactLambdaKernel.relativeMomentBound` | gap |
| `VPSP.R4NoncompactLambdaRelativeEvidence.relativeEvidenceBound` | gap |
| `VPSP.R4NoncompactLambdaRelativeEvidence.relativeTVBound` | gap |
| `VPSP.R4NoncompactLambdaRelativeEvidence.path_convergence_GC` | gap |

## Disposition

R4 remains `priority_unverified`. No claim, audit, gate, or submission
status is changed by this note. The next actionable step is to write the
twelve Lean atoms above, register them in
`scripts/NSRTrustedBoundary.lean`, and rerun the trusted-boundary script.
This audit will be rerun after that step lands.
