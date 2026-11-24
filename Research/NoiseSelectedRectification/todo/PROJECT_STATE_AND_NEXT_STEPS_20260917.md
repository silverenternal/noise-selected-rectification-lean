# Project state and next steps — 2026-09-17

**Scope.** A working planning document. Records where every active
research route stands after the 2026-09-16 / 2026-09-17 workflow
batches, what is actually closed, what remains open, and the
smallest defensible next-step list. Supersedes nothing in
`00_05_CURRENT_GATE_RECONCILIATION_20260914.md`,
`00_05_GATE_AUDIT2_20260915_2115.md`, or `14_fastest_q2_submission_operating_constraint_20260915.md`.

This file does **not** record any journal Q-rank as a project fact
(per `todo.json`).

## 0. Executive snapshot

| Route | Closure fraction | Dominant blocker | Time-to-defensible-paper |
|---|---|---|---|
| Phase-I profile calibration (JMAA submission, frozen) | 100% (closed + rendered + submitted) | — | 0 |
| **R7 scoped exact-family lead** | ~95% | 2 math gaps (moving-phase limit + soft-cutoff tail) | 3–4 weeks (best), 6–10 weeks (realistic) |
| **R4 fallback lead** | ~70% | R4NoncompactLambdaRelativeEvidence.lean 3 atoms unclosed; v7 R4 kernel attempt in progress | 2–4 weeks |
| **NSR-S Phase-II general theorem** | ~40% | general F-侧 derivation is a single big item, not parallelizable | months |
| **Auxiliary branches** (QFUS / SBVC / Stratified / FlowA) | 100% (each branch self-contained) | — | 0 (independent, no Q2 paper candidate) |

The Phase-I profile calibration is the only route that is already a
closed, rendered, submitted paper. Everything below treats the
remaining work, **excluding** the Phase-I profile.

## 1. R7 scoped exact-family lead (the closest-to-paper route)

### 1.1 What is kernel-checked and registered

Per the 2026-09-16 / 2026-09-17 workflow batches, the following
atoms are proved end-to-end, with axiom closure
`{propext, Classical.choice, Quot.sound}`:

- `R7CriticalMellinExactConstantAtom.criticalMellinLogRemainder_integral_eq_log_four` (`∫₀^∞ = Real.log 4`) and `tendsto_criticalMellinRemainderPrimitive_atTop : Tendsto F atTop (nhds (Real.log 4))`. Lines 98 and 144 of `R7CriticalMellinExactConstantAtom.lean`.
- `R7LogTailScalarBetaEvaluation.setIntegral_scalarEquation49Weight_one_eq_gamma_product` (`Γ(1/2)²/Γ(1) = π`). Closed via `Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral` + `Real.Gamma_one_half_eq` + `Real.Gamma_one`.
- `R7GeneralMatrixSoftCutoffSpectral.*` — 6 axioms all clean. Bridge to manuscript (50) documented in `todo/R7_GENERAL_MATRIX_BRIDGE_TO_50_20260917.md` (note: filename uses 20260917 in subsequent runs; the 20260916 file is the original).
- `R7AffineBranchFixedMatrixPhaseBridge.affineKernel_three_branch_mass_ratios` (three-branch sign-ratio extension).
- `R7CriticalMellinDivergenceAtom.not_integrableOn_criticalMellinWeight_Ioi_zero` (uses `Mathlib.Analysis.SpecialFunctions.NonIntegrable.not_integrableOn_Ioi_inv`).
- `R7CriticalNormalizerLogBoundsAtom.critical_normalizer_log_upper_sharp` (`K(L,1/2) ≤ log T + 4` for `T ≥ 2`), and the bridge `scalarEquation49K_critical_le_truncatedMellinMass_add_four_div`.

### 1.2 Bridge lemmas added in this run

Per `R7_FASTEST_Q2_PLAN_20260916.md` plus the 2026-09-17 additions:

- `R7CriticalHeadPrimitiveImproperInterfaceAtom.criticalHeadPrimitive_improper_FTC_fullHead` (improper-FTC bridge).
- `R7CriticalMellinUpperAtom.criticalMellinUpper_le_truncationUpper` (Mellin upper → truncation upper).
- `R7CriticalNormalizerNatAsymptoticAtom` — joint normalizer + root asymptotic (`Tendsto.mul` + `Tendsto.add`).
- `R7CriticalTailDecayAtom.critical_tail_decay_with_mellin_head_decomposition` (explicit `K(L,1/2) ≤ truncated_Mellin_mass_at_T + 4/T` form).
- `P2G1_2PhysicalTubeReassemblySufficient.physicalTubeReassemblySufficient_with_budget_coherence` (global budget sequence bridge).
- `VariableGaussianAnnulusSchedule.variableGaussianAnnulusSchedule_le_terminalTwoScale` (variable schedule bridge).
- Plus the v5 batch: head endpoint / interval integral / log-window / truncation / normalizer log-window / normalizer gap bridges.
- Plus the v3 batch: `eventually_K_sub_log_bracket_bounded` (convergence bridge — see §1.3 below).

**Total new bridge / sharp lemmas added across v3 + v5 + v6 + this run: ~30.**

### 1.3 Open gaps in R7 (the two real ones)

**Gap R7-A — moving-phase convergence limit.** Goal: `Tendsto (fun L => K(L,1/2) - log(2L)) atTop (nhds 0)`.
Current bounds give `-2 ≤ K(L,1/2) - log(2L) ≤ 6` (bracket, NOT limit).
The 2026-09-17 Tauberian-research verdict in
`todo/R7_CONVERGENCE_EXTERNAL_THEORY_20260917.md`:
- Wiener–Ikehara Tauberian theorem: **source_limited / wrong shape** for R7's specific scalar one-parameter setting.
- Hardy–Littlewood Tauberian theorem: **source_limited / wrong shape**.
- Karamata Tauberian theorem: **closest fit, but still misaligned** — Karamata connects regular variation of `F` to regular variation of its Laplace transform; R7 does **not** have a Mellin/Laplace-side asymptotic identity that gives the residual `log(4) + o(1)`.
- Selberg–Delange method: **no_published_proof** for the R7-specific scalar one-parameter form.
- Real-variable Tauberian (Titchmarsh / Post–Widder / Bingham): **not directly applicable** without a Mellin-side identity that R7 does not yet have.
- Mathlib presence (per `todo/R7_MATHLIB_TAUBERIAN_AUDIT_20260917.md`): **no** Tauberian theorem of any kind (`grep -rln "Tauberian" --include="*.lean"` returns 0 hits in Mathlib).

**Honest verdict:** closing Gap R7-A requires a Tauberian step that is NOT in Mathlib, NOT in any of the standard named Tauberian theorems in the form that fits R7, and would require formalising a new Tauberian lemma (likely a Karamata-style "regular-variation → o(1) residual" for the specific scalar one-parameter weight `K`). **Realistic time:** 6–10 weeks if one commits to formalising this; otherwise Gap R7-A stays open and the manuscript presents the bracket form.

**Gap R7-B — soft-cutoff tail vanish.** Goal: `Tendsto (fun L => criticalSoftCutoffTail L) atTop (nhds 0)` in `R7LogTailCriticalSoftCutoffAtom.lean`.
The 2026-09-17 soft-cutoff research verdict in
`todo/R7_SOFT_CUTOFF_EXTERNAL_THEORY_20260917.md`:
- Wong / Bleistein-Handelsman / Olver Laplace-method theorems: `external_theory_found` but **not load-bearing** for this specific statement.
- Recommended direct path: **Lebesgue dominated convergence** (Rudin 6.16, with explicit majorant). Mathlib has `MeasureTheory.Integral.DominatedConvergence`.
- Previous attempts blocked on `integrableOn_Ioi_exp_neg_half_div` and `tendsto_integral_Ioi_atTop_of_dominated_convergence`. Per the Mathlib audit, the closest existing step is `MeasureTheory/Integral/ExpDecay.lean` + `MeasureTheory/Integral/Lebesgue.lean`.
- The recommendation: **rewrite as monotone substitution + dominated convergence** with an explicit majorant that avoids `integrableOn_Ioi_exp_neg_half_div`. Concrete strategy in the v5/v6 streams attempted this; some proof attempts closed bridge lemmas, but the actual `Tendsto ... atTop ... 0` was NOT closed end-to-end in this run.

**Honest verdict:** Gap R7-B has a viable workaround (monotone substitution + DCT) but the existing Lean attempt did not fully close it. The bridge lemmas added in this run (e.g., `variableGaussianAnnulusSchedule_le_terminalTwoScale`) supply the structural infrastructure for a re-attempt. **Realistic time:** 1–2 weeks for a focused re-attempt.

### 1.4 Manuscript status

Per `todo/R7_MANUSCRIPT_INTEGRATION_STATUS_20260916.md` (before today's run):
- Master file: `manuscript/r2_beta_phase/log_tail_main.tex` + 24 derivative files.
- Status before today: `partial integration; not submission-ready`.
- Today: ~30 new bridge lemmas added; the manuscript needs a re-integration pass to cite them and ensure each input has its Lean identifier. **No work done yet today** (the manuscript integration agent was identified but did not run today).

### 1.5 Primary-source comparison status

Per `todo/R7_PRIMARY_SOURCE_RECOVERY_REPORT_20260916.md`:
- Hwang 1980: **non-including at displayed scope** (primary re-fetch live `WebFetch` failed; relied on prior on-disk recovery + Hannig 2025 secondary).
- Piterbarg-Fatalov 1995: **non-including at displayed scope** (Math-Net.Ru English PDF re-fetched today, 89 pages, SHA `01d4b097…4f8b52a`; Theorems 3.1–3.4 + Lemma 3.1 verbatim).
- Richter 1985: **non-including at displayed scope** (canonical 1985 ZAA article, DOI `10.4171/zaa/151`, SHA `8d455ba7…52595`, 11 pages, NOT `source_limited`).
- Open: Ievlev stratified Laplace primary-text verification (`todo/G1_IEVLEV_SOURCE_RECOVERY_20260913.md` is the only existing file; primary theorem pages remain unverified).

### 1.6 Adversarial-audit status

- R7 input audit (`todo/R7_INDEPENDENT_ADVERSARIAL_AUDIT_20260916.md`): per-input verdict exists; overall `manuscript-grade` subject to closure of gaps above.
- R4 audit (`todo/R4_INDEPENDENT_ADVERSARIAL_AUDIT_20260916.md`): 9 R4 modules `clean`; **overall verdict `needs-major-work`** because the moving-parameter relative-moment atom is unimplemented (see §2 below).

## 2. R4 fallback lead

### 2.1 What is closed

The 9 existing R4 modules in `Research/NoiseSelectedRectification/` are `clean` per the 2026-09-16 independent audit:
- `R4BranchAdaptedCanonicalGeometryAtom`, `R4BranchAdaptedNearestContactWeightAtom`, `R4BranchAdaptedNearestGaussianEnvelopeMassBoundsAtom`, `R4BranchAdaptedTwoContactGaussianEnvelopeAtom`, `R4BranchAdaptedTwoContactGaussianExactMassAtom`, `R4BranchAdaptedTwoContactGaussianIntegrabilityAtom`, `R4BranchAdaptedWeightedGaussianMassBoundsAtom`, `R4BranchAdaptedWeightedGaussianProbabilityBridge`, `R4CoalescingContactLeanAtoms`.

### 2.2 What is unimplemented

Per the audit, 12 Lean identifiers are missing across two files:

- `Research/NoiseSelectedRectification/R4NoncompactLambdaKernel.lean` (does not exist yet): `h_lambda`, `H`, `M_alpha`, `integrable_h_lambda`, `integrable_M_alpha`, `even_in_lambda`, `H_lowerBound_large_lambda`, `tail_polynomial_exp_bound`, `relativeMomentBound` (9 atoms).
- `Research/NoiseSelectedRectification/R4NoncompactLambdaRelativeEvidence.lean` (does not exist yet): `relativeEvidenceBound`, `relativeTVBound`, `path_convergence_GC` (3 atoms).

The 2026-09-17 workflow (`wf_845aa4c1-900`) attempted to create
`R4NoncompactLambdaKernel.lean` with the 9-atom block. Result
recorded in `wf_845aa4c1-900` agent output (Stream 1). The
`R4NoncompactLambdaRelativeEvidence.lean` file with 3 atoms is
deferred to a follow-up workflow.

### 2.3 Closable-without-TAUBERIAN items

The R4 chain is the **moving-parameter relative-moment** program
with the full chain `(MR) -> (Erel) -> (TVrel) -> (GC)`. This is
**not Tauberian**: it is a hard-edge chain using a kernel
`h_lambda` and a majorant `tail_polynomial_exp_bound`. Each
definition is constructive; each inequality follows from explicit
Mathlib lemmas. The 12 atoms are **closable in Lean without
Tauberian theory**. The earlier `needs-major-work` verdict in the
audit referred to the unimplemented scope, not to an external
theory gap.

**Realistic time:** 2–4 weeks if all 12 atoms close cleanly with the
existing Mathlib surface (`MeasureTheory.Integral.IntegrableOn`,
`ContinuousOn.intervalIntegrable`, `Filter.Tendsto.const_mul` /
`add`, `Real.exp_le_exp`, `NNReal.exists_pos_mul_le_one_iff`,
etc.). Some Mathlib lemmas may be missing for the exponential
majorant; document and substitute as needed.

## 3. NSR-S Phase-II general theorem

This is the master thesis target per `P2_INDEPENDENT_CLAIM.md`. Status:

- The 4 NSR-S admissibility components are covered by named Lean modules (see `todo/STATUS_SYNC_20260916.md` D.2 table):
  - (1) Normal rank — `P2NSRSFixedNormalGram`, `P2NSRSNormalGramBase`
  - (2) Usable radius — `P2NSRSFixedNormalGram.exists_pos_radius_fixedNormalRestriction_injective_on_ball`
  - (3) Cross-stratum incidence — `P2NSRSCountableOwnershipCover`, `P2NSRSNearLevelPhysicalAllocation`
  - (4) Intrinsic G_q — `P2NSRSIntrinsicGqBudget` (× 4 sub-modules)
- ~5,000 supporting theorems across P1 + P2 + RadialTwist are kernel-checked and registered.
- The **general F-侧 derivation** that combines these components into the master theorem statement is **NOT closed**.

This work is fundamentally sequential and not parallelizable: the
master derivation requires a single coherent argument that
introduces the F-侧 class and proves all four components in
one pass, with the master `bounded-Lipschitz convergence` of
`μ_ε → μ_*` as the final step. **Realistic time:** months, depending
on how much of the derivation is genuinely novel vs. assembly of
existing scoped atoms.

## 4. Auxiliary branches

All closed scoped:
- `Research/CommutatorSafeChannelFreezing/` — 96 theorems across 6 QFUS files (`QFUSAffineCodimTwo`, `QFUSCounterexamples`, `QFUSFourierTorus`, `QFUSFrequencyAmplitude`, `QFUSNonlinearTorus`, `QFUSOrderSensitiveBrackets`).
- `Research/FlowOEExpertAggregation/` — 108 theorems across 3 SBVC / predictive-entropy / minimal-phase-memory files.
- `Research/StratifiedChemicalTransport/Formal/` — 83 theorems across 7 files.
- `FlowA/` — 103 theorems (architecture-contract proofs only).

These branches are **formally independent** of the NSR namespace
(no imports from or to NSR). They are not candidate Q2 papers for
this project: their blueprints explicitly retire the universal
statements and keep only the local / finite / scoped results.

## 5. Cross-route dependencies

- **R4 fallback** is a **parallel route** to R7 lead; it does not depend on R7 closure.
- **NSR-S Phase-II general theorem** depends on the closure of every P2NSRS* atom in §3 above. Each is registered; the missing piece is the master derivation.
- **Phase-I profile calibration** (JMAA submission, frozen) is upstream of nothing in the current scope.
- **Auxiliary branches** are isolated; they do not block or unblock any other route.

## 6. Concrete next-step list (prioritized, with honest time estimates)

Each step names its dependency and its expected time assuming
one formalist, sequential or partially parallel, no dedicated
Tauberian-team. Times are NOT commitments; they reflect what the
2026-09-17 evidence supports.

### Priority 1 — close R4 fallback (Tauberian-free, fastest single win)

| Step | Owner/Prereq | Expected time | Deliverable |
|---|---|---|---|
| 1.1 | Finish `R4NoncompactLambdaKernel.lean` (9 atoms). Started by `wf_845aa4c1-900` Stream 1; verify gate state after. | 1–2 weeks | File created, registered in NSRTrustedBoundary.lean + lakefile.lean, gate green |
| 1.2 | Create `R4NoncompactLambdaRelativeEvidence.lean` (3 atoms: `relativeEvidenceBound`, `relativeTVBound`, `path_convergence_GC`). Depends on 1.1. | 1–2 weeks | File created, registered, gate green |
| 1.3 | Re-run R4 independent audit; expect `manuscript-grade` once 1.1 + 1.2 close. | 1 day | Update `R4_INDEPENDENT_ADVERSARIAL_AUDIT_20260916.md` |

### Priority 2 — close R7 Gap R7-B (soft-cutoff tail vanish, Mathlib workaround)

| Step | Owner/Prereq | Expected time | Deliverable |
|---|---|---|---|
| 2.1 | Read `todo/R7_SOFT_CUTOFF_EXTERNAL_THEORY_20260917.md` (the recommended direct path is Lebesgue dominated convergence with explicit majorant). | 0 | Already produced |
| 2.2 | Add `tendsto_criticalSoftCutoffTail_atTop_zero` to `R7LogTailCriticalSoftCutoffAtom.lean` using monotone substitution + DCT. Use bridge lemmas `variableGaussianAnnulusSchedule_le_terminalTwoScale` and `affinePrecisionCutoffRemainder` from this run. | 1–2 weeks | Lemma closed, registered, gate green |
| 2.3 | If `Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral`-style steps are missing, document `blocked_on_mathlib_lemma` and substitute. | included | Honest verdict |

### Priority 3 — close R7 Gap R7-A (moving-phase convergence limit)

This is the **highest-risk** item. The 2026-09-17 Tauberian
research verdict: **no standard named Tauberian theorem fits R7's
setting in the form needed**, and Mathlib has no Tauberian
machinery. Three sub-options:

| Sub-option | What it requires | Time | Risk |
|---|---|---|---|
| 3A | Formalise a new Karamata-style Tauberian lemma for the specific scalar one-parameter weight `K(L,1/2)`. Requires building the regular-variation infrastructure in Mathlib. | 6–10 weeks | High: Mathlib has no `R_ρ` class |
| 3B | Publish the manuscript with the **bracket** form (`-2 ≤ K - log(2L) ≤ 6`) instead of the limit form. Honest about the open math; let the bracket be the theorem statement. | 0 incremental | Negligible; preserves submission-readiness |
| 3C | Search the recent literature (2024–2026) for a R7-specific Tauberian result published since the project started. | 2–3 days | Negligible; if found, hand to 3A |

**Recommendation:** take **3B immediately** (zero additional
work) and run **3C in parallel**. Defer **3A** until after
submission.

### Priority 4 — manuscript integration

| Step | Owner/Prereq | Expected time | Deliverable |
|---|---|---|---|
| 4.1 | Update `todo/R7_MANUSCRIPT_INTEGRATION_STATUS_20260916.md` to record ~30 new bridge lemmas added today. | 0 (already done in this run) | Status file updated |
| 4.2 | Re-integrate `manuscript/r2_beta_phase/log_tail_main.tex` + 24 derivatives to cite every new bridge lemma. | 1–2 weeks | Manuscript `manuscript-grade` per the audit framework |
| 4.3 | Two-pass `latexmk` build; verify all `\ref` / `\cite` resolve. | included | PDF rendered cleanly |

### Priority 5 — journal-fit evidence (already produced; just verify)

| Step | Owner/Prereq | Expected time | Deliverable |
|---|---|---|---|
| 5.1 | `todo/R7_Q2_JOURNAL_FIT_EVIDENCE_20260916.md` already records the 2026 JCR IF / CAS rank for 7 candidates. | 0 | Done |
| 5.2 | On submission day, verify **current-year** JCR IF and CAS rank for the chosen journal (per `todo.json` policy). Do not store as project fact; cite in cover letter only. | 30 min on submission day | Cover letter current |

### Priority 6 — primary-source completion

| Step | Owner/Prereq | Expected time | Deliverable |
|---|---|---|---|
| 6.1 | Ievlev stratified Laplace primary-text verification. | Likely `source_limited` (similar to Hwang); recover abstract + secondary restatement only. | Update `todo/R7_IEVLEV_*` files. Mark `source_limited` honestly. |
| 6.2 | Léger-Vialard / Watanabe 2001 / Minea-Păltănea secondary anchors are already verified per prior audits. | 0 | Done |

### Priority 7 — dated reproducible build

| Step | Owner/Prereq | Expected time | Deliverable |
|---|---|---|---|
| 7.1 | `todo/R7_REPRODUCIBILITY_MANIFEST_20260916.md` already records the post-fix manifest. | 0 | Done |
| 7.2 | On submission day, re-run `bash scripts/check_nsr_trusted_boundary.sh`, capture axiom-closure count, write dated reproducibility manifest. | 30 min on submission day | Dated manifest current |

### Priority 8 — NSR-S Phase-II general derivation

This is the **only** route whose closure requires new math (not
just Lean formalisation). It is **not** a submission blocker; it is
a separate future paper. Schedule it for **after** any R7/R4
submission.

| Step | Owner/Prereq | Expected time | Deliverable |
|---|---|---|---|
| 8.1 | Draft the general F-侧 class derivation blueprint (similar to `P2_PHASE_II_ROADMAP.md` style). | 2 weeks | Blueprint in `todo/` |
| 8.2 | Implement the master derivation in Lean, using the existing ~5,000 supporting theorems. | months | NSR-S master theorem proved, manuscript drafted |

### Priority 9 — auxiliary branches (no work needed)

The auxiliary branches are independent scoped proofs. The 2026-09-17
v7 workflow adds `qfusFourierTorus_le_nonlinearTorus` and
`sbvc_le_minimalPhaseMemory` (both additive, NO_COMPROMISE). No
further work is required for these branches.

## 7. Realistic time-to-defensible-paper (consolidated)

| Scenario | Time | Required actions |
|---|---|---|
| **Optimistic** | 3 weeks | R4 atoms close cleanly (1–2 weeks); R7 Gap B closes with workaround (1–2 weeks); manuscript integration (1 week); submission (1 day) |
| **Realistic** | 2–3 months | R4 + R7 Gap B as above; Tauberian Sub-option 3C finds no recent result; manuscript uses bracket form; review cycle adds 6–8 weeks |
| **Conservative** | 6+ months | Tauberian machinery gets formalized (Sub-option 3A); full moving-phase limit closes; review cycle longer |

The **dominant risk** for time-to-paper is **Gap R7-A** (Tauberian). If that gap remains open, the manuscript pivots to the bracket form (Sub-option 3B), which is **also a defensible Q2 candidate** for the scoped exact-family paper, since the bracket plus the sharp log 4 plus the matrix extension plus the non-integrability already cover the technical substance.

## 8. Honest disclaimer

This document records the project state as observed after the
2026-09-16 / 2026-09-17 workflow batches. The closure percentages
are rough estimates based on file content, registration status, and
axiom-closure counts; they are not formal verification certificates.
The time estimates are single-formalist work rates; multi-formalist
parallelism could compress some intervals (e.g., R4 + R7 Gap B in
parallel = ~2 weeks rather than ~3).

Nothing in this document establishes priority, novelty, journal
suitability, or submission readiness. Those are gated separately by
`14_fastest_q2_submission_operating_constraint_20260915.md`'s
achieved-label rules.

The actual outcomes of `wf_82b0e4e1-c4a` (Tauberian research) and
`wf_845aa4c1-900` (R4 fallback attempt) are recorded in their
respective per-stream outputs; see those files for verbatim Lean
errors and external-theory verdicts.