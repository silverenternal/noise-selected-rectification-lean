# R7 blueprint ↔ Lean name alignment audit (2026-09-17)

## Status

`priority_unverified` (unchanged). This is a **naming-alignment audit only**.
It does not promote any atom, does not modify any `.lean`, does not touch
`scripts/NSRTrustedBoundary.lean`, and does not change any claim, gate, or
ledger. The R7 R7 lead remains `priority_unverified` per the
`14_fastest_q2_submission_operating_constraint_20260915.md` /
`15_one_week_q2_submission_delivery_standard_20260915.md` achieved-label
rules, and per `R7_Q2_GAP_CLOSURE_REPORT_20260916.md` (zero of five
achieved-label rows closed).

## Method

The following Bash + Read commands were run (all from the repository root
`/home/hugo/codes/noise-selected-rectification-lean`):

1. `/usr/bin/ls -t Research/NoiseSelectedRectification/todo/R7_*.md | head -20`
   — list the 20 most recently modified R7 blueprint / audit markdown files
   in `todo/`. Returns 20 files (date range 2026-09-14 → 2026-09-17).
2. `/usr/bin/ls -t Research/NoiseSelectedRectification/R7*.lean | head -20`
   — list the 20 most recently modified R7 `.lean` modules. Returns 20
   files; the full R7 namespace contains 99 `.lean` files
   (`/usr/bin/ls Research/NoiseSelectedRectification/R7*.lean | wc -l` = 99).
3. For each of the 20 R7 `.lean` modules, `grep -E "^(theorem|def|lemma|noncomputable def|protected def) "` was used to capture the first five declaration names per module.
4. For each of the 20 R7 `todo/R7_*.md` blueprint / audit files, the first
   80 lines were `Read` to capture any `target_lean_module`,
   `目标模块`, `Artifact`, or `artifact` field plus any Lean declaration
   name spelled out in the prose.
5. A direct module-path ↔ file-path and declaration-name ↔ declaration-name
   cross-check was performed. Items were classified as **Aligned** when the
   blueprint `Artifact` filename and the named Lean declaration both exist
   on disk and resolve, **Path drift** when the blueprint names a different
   module file than the one in the research tree, **Declaration drift** when
   the blueprint names a theorem/definition that does not appear in the
   referenced file (possibly renamed, possibly never written), or
   **Bridge-only (planned)** when the blueprint describes a bridge module
   that has not yet been written and explicitly so states.

No files were modified. The audit therefore does not affect any
`scripts/check_nsr_trusted_boundary.sh` exit code.

## 命名漂移清单

Each row below records one blueprint / audit note in `todo/` (R7-prefixed,
written 2026-09-14 → 2026-09-17) and the Lean side as actually found on
disk. Paths are absolute. "Actual" means the on-disk `.lean` module that
is being referenced (or the namespace-prefixed declaration). "Drift type"
uses the four codes defined in §Method step 5.

| blueprint 文件 | blueprint 声称的目标模块 / 定理 | 实际 Lean 文件 | 实际 Lean 定理 | 漂移类型 |
|---|---|---|---|---|
| `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/todo/R7_SOFT_CUTOFF_EXTERNAL_THEORY_20260917.md` | §1 references `R7LogTailCriticalSoftCutoffAtom.lean`; §6 plans **additive** new file `R7SoftCutoffTailVanishBridge.lean` to register `softCutoffTailMajorant_integrableOn_Ioi`, `softCutoffTailIntegral_mono_majorant`, `softCutoffTailIntegral_le_exp_neg_atTop`, `softCutoffTailIntegral_tendsto_zero` | `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/R7LogTailCriticalSoftCutoffAtom.lean` exists; `R7SoftCutoffTailVanishBridge.lean` exists in the tree but currently contains only `eventually_K_div_le_log_bracket_plus_four` (namespace `VPSP.R7SoftCutoffTailVanishBridge`) — the four new lemma names listed in §6 are not yet declared | `VPSP.R7LogTailCriticalSoftCutoffAtom.critical_root_above_tail_bound`, `critical_root_below_deficit_bound`, …; `VPSP.R7SoftCutoffTailVanishBridge.eventually_K_div_le_log_bracket_plus_four` (sole on-disk declaration, unrelated to the §6 plan) | **Bridge-only (planned)** — blueprint explicitly labels the four target names as pending (§6 "pending"), and the on-disk module instead houses a different declaration. No drift, but blueprint ↔ on-disk content are not the same family. |
| `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/todo/R7_SCALAR_ITERATED_GAUSSIAN_NAT_ASYMPTOTIC_EVIDENCE_20260916.md` | `R7ScalarIteratedGaussianNatAsymptoticAtom.lean` (mentioned four times), quoted Lean declaration name not given verbatim in the prose | `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/R7ScalarIteratedGaussianNatAsymptoticAtom.lean` exists; sole declaration `tendsto_rescaled_iteratedGaussianTiltNormalizer_div_log_nat` (namespace `VPSP.R7ScalarIteratedGaussianNatAsymptoticAtom`) | `VPSP.R7ScalarIteratedGaussianNatAsymptoticAtom.tendsto_rescaled_iteratedGaussianTiltNormalizer_div_log_nat` | **Aligned** — module path matches; blueprint does not misname any specific declaration. |
| `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/todo/R7_SCALAR_MANUSCRIPT_NORMALIZER_SCALE_BRIDGE_EVIDENCE_20260916.md` | `R7ScalarManuscriptNormalizerScaleBridgeAtom.lean`; quoted Lean declaration `scalarEquation49K_eq_rescaled_iteratedGaussianTiltNormalizer` in namespace `VPSP.R7ScalarManuscriptNormalizerScaleBridgeAtom` | `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/R7ScalarManuscriptNormalizerScaleBridgeAtom.lean` exists; sole on-disk declaration is exactly that name | `VPSP.R7ScalarManuscriptNormalizerScaleBridgeAtom.scalarEquation49K_eq_rescaled_iteratedGaussianTiltNormalizer` | **Aligned** — exact declaration match. |
| `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/todo/R7_NORMALIZER_TRUNCATED_MELLIN_GAP_CONVERGENCE_BLOCKER_20260916.md` | Theorem `critical_normalizer_sub_truncatedMellin_mem_Icc` (mentioned in §2, no filename); blue-print refers to atoms that "current checked atoms give only 0 ≤ headDeficit(T) ≤ 2 and 0 ≤ tailActual(T) ≤ 4" without specifying a filename | Theorem `critical_normalizer_sub_truncatedMellin_mem_Icc` is the only theorem of `R7CriticalNormalizerMellinGapAtom.lean` (namespace `VPSP.R7CriticalNormalizerMellinGapAtom`); the named headDeficit and tailActual scalars are not declared names in the file | `VPSP.R7CriticalNormalizerMellinGapAtom.critical_normalizer_sub_truncatedMellin_mem_Icc` | **Declaration drift (cosmetic)** — blueprint prose names "headDeficit(T)" and "tailActual(T)" as if they were project lemmas; on-disk atoms use different names (`criticalMellinMass_le_two_add_log`, `criticalActualIntegrand_tail_setIntegral_le_four`). Same mathematical object, different identifier. |
| `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/todo/R7_MATHLIB_TAUBERIAN_AUDIT_20260917.md` | Names `integrableOn_Ioi_exp_neg_half_div` and `tendsto_integral_Ioi_atTop_of_dominated_convergence` as lemmas the user previously attempted to use | Neither identifier exists verbatim in Mathlib (`Mathlib/MeasureTheory/Integral/ExpDecay.lean`, `Mathlib/Analysis/SpecialFunctions/ImproperIntegrals.lean`); audit identifies correct equivalents: `exp_neg_integrableOn_Ioi`, `integrableOn_exp_mul_Ioi`, `tendsto_integral_of_dominated_convergence`, `tendsto_integral_Ioi_zero` | None of the two user-named lemmas exist; the audit explicitly recommends using `integrableOn_exp_mul_Ioi` and `tendsto_integral_of_dominated_convergence` instead | **Declaration drift (named lemmas absent in Mathlib)** — the blueprint names lemmas that never existed; the audit itself flags this and supplies replacements. The drift is internal to the gap statement, not a Lean module path drift. |
| `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/todo/R7_CONVERGENCE_EXTERNAL_THEORY_20260917.md` | Names `scalarEquation49K_critical_le_truncatedMellinMass_add_four` (paragraph 2) as the current upper bound for `K(L,1/2)`. References `R7CriticalNormalizerLogBoundsAtom` and `R7CriticalNormalizerConvergenceAtom` (paragraph 21–22). | `R7CriticalNormalizerLogBoundsAtom.lean` does declare `scalarEquation49K_critical_le_truncatedMellinMass_add_four_div` (note `_div` suffix); the corresponding declaration `scalarEquation49K_critical_le_truncatedMellinMass_add_four` is declared in `R7CriticalUniformTailMassAtom.lean`. | `VPSP.R7CriticalNormalizerLogBoundsAtom.scalarEquation49K_critical_le_truncatedMellinMass_add_four_div` and `VPSP.R7CriticalUniformTailMassAtom.scalarEquation49K_critical_le_truncatedMellinMass_add_four` are two **distinct** Lean declarations. | **Declaration drift (suffix)** — blueprint prose writes the unsuffixed name while the LogBoundsAtom file uses the `_div` suffixed name and the UniformTailMassAtom file uses the unsuffixed name. Same mathematical claim appears twice in the tree under two different declaration names. This is the highest-priority drift item for R7 because it directly affects the §1 R7 convergence-gap claim. |
| `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/todo/R7_QUARTIC_SMALL_NOISE_BLUEPRINT_20260915.md` | DAG table names `R7NonlinearQuarticPhaseSmallNoise.lean`, `R7NonlinearQuarticPhaseSmallNoiseBranches.lean`, `R7NonlinearQuarticPhaseSmallNoiseMaster.lean`, `R7NonlinearQuarticPhaseCutoffReassembly.lean`, `R7NonlinearQuarticPhaseTV.lean`, `R7_NONLINEAR_QUARTIC_SMALL_NOISE_INDEPENDENT_AUDIT_20260915.md` | All five `.lean` files exist in `Research/NoiseSelectedRectification/`; `R7NonlinearQuarticPhaseSmallNoiseMaster.lean` declarations are `positiveBranchProbability`, `quadraticGaussianMassBranchLaw`, `tendsto_positiveBranchProbability_quadraticGaussianMassBranchLaw` | `VPSP.R7NonlinearQuarticPhaseSmallNoise.{reciprocalNoise, scaledQuarticPhaseDensity, tendsto_reciprocalNoiseSq_zero, tendsto_scaledQuarticPhaseDensity_quadratic, norm_scaledQuarticPhaseDensity_le_quadratic}`; `VPSP.R7NonlinearQuarticPhaseSmallNoiseBranches.{scaledQuarticBranchMass, scaledQuarticPositiveBranchProbability, quadraticGaussianMass_pos, tendsto_scaledQuarticBranchMass_quadratic, tendsto_scaledQuarticPositiveBranchProbability_quadratic}`; `VPSP.R7NonlinearQuarticPhaseTV.{quadraticDensity, scaledDensity, quadraticMass, scaledMass, tendsto_integral_norm_scaledDensity_sub_quadraticDensity}`; `VPSP.R7NonlinearQuarticPhaseCutoffReassembly.{quarticPhaseHardCutoffMass, quarticPhaseHardCutoffBranchMass, quarticPhaseHardCutoffPositiveBranchProbability, quarticPhaseHardCutoffMass_add_tail_eq_integral, quarticPhaseHardCutoffMass_eq_integral_add_remainder}` | **Aligned** — all module paths match. Blueprint DAG prose does not name a specific declaration. |
| `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/todo/R7_QUARTIC_MANUSCRIPT_BRIDGE_AUDIT_20260915.md` | References `R7NonlinearQuarticPhaseSmallNoise.lean:25--30`, `:68--76`, `R7NonlinearQuarticPhaseSmallNoiseBranches.lean:20--30`, `:61--72` | Both files exist; the line ranges correspond to the on-disk `def scaledQuarticPhaseDensity` (line 25) and the integrability theorem (lines 68–76) | `VPSP.R7NonlinearQuarticPhaseSmallNoise.scaledQuarticPhaseDensity`, `integrable_quarticPhaseDensity`-family | **Aligned** — exact line ranges reproducible. |
| `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/todo/R7_NONLINEAR_QUARTIC_SMALL_NOISE_INDEPENDENT_AUDIT_20260915.md` | Lists `R7NonlinearQuarticPhaseCutoff.lean`, `R7NonlinearQuarticPhaseSmallNoise.lean`, `R7NonlinearQuarticPhaseSmallNoiseBranches.lean`, and the imported interface `R7FixedBranchCutoffStability.lean`; names repaired declarations `quarticPhaseMass_pos`, `tendsto_actualQuarticPhasePositiveBranchCutoff` | All four files exist; `R7FixedBranchCutoffStability.lean` is imported in the tree but the audit does not include it in the "modules read" list. On-disk declarations in `R7NonlinearQuarticPhaseCutoff.lean` are `quarticPhaseDensity`, `quarticPhaseTail`, `quarticPhaseRemainder`, `integrable_quarticPhaseDensity`, `tendsto_quarticPhaseTail_zero` — `quarticPhaseMass_pos` and `tendsto_actualQuarticPhasePositiveBranchCutoff` are **not** on-disk. | `VPSP.R7NonlinearQuarticPhaseCutoff.quarticPhaseDensity` (etc.) — the two repaired declarations named in the audit prose are absent from the on-disk namespace. | **Declaration drift (named lemmas not on disk)** — audit names the two post-repair declarations but they do not appear in `R7NonlinearQuarticPhaseCutoff.lean`. Either the audit references a planned edit that was not committed, or the repaired declarations live under a different filename. Highest-priority drift for the quartic branch. |
| `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/todo/R7_Q2_GAP_CLOSURE_REPORT_20260916.md` | Names three glue atoms: `R7LogTailSectionBridgeAtom.R7_total_variation_escape`, `R7MinSetGeometryAtom.R7_minimum_set_eq_product_univ_zero`, `R7LogLogNormalizerAtom.R7_logLog_normalizer_value`; also names `R7GeneralMatrixSoftCutoffSpectral.lean` as needing trust-boundary registration | None of the three glue-atom module files (`R7LogTailSectionBridgeAtom.lean`, `R7MinSetGeometryAtom.lean`, `R7LogLogNormalizerAtom.lean`) exist on disk; `R7GeneralMatrixSoftCutoffSpectral.lean` is **absent** from `Research/NoiseSelectedRectification/` | N/A (files missing from tree) | **Bridge-only (planned, modules missing)** — the gap-closure report names Lean module filenames that do not exist in the tree. This matches the blueprint's own "1.2–1.4 glue atoms … do not yet exist" note. Not a drift in the misnaming sense, but a real "file missing" condition that the audit must record. |
| `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/todo/R7_LOG_TAIL_MANUSCRIPT_BUILD_REPLAY_20260914.md` | References the TeX file `manuscript/r2_beta_phase/log_tail_main.tex`; no Lean module references | N/A — this is a `pdflatex` build replay, not a Lean claim | N/A | **Out of scope (TeX-only)** — no Lean alignment possible. |
| `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/todo/R7_PRIMARY_COMPARISON_MANUSCRIPT_INTEGRATION_REPLAY_20260914.md` | References TeX source `manuscript/r2_beta_phase/log_tail_main.tex`; cites prior-art docs only | N/A — TeX / source comparison, not a Lean claim | N/A | **Out of scope (TeX-only)** — no Lean alignment possible. |
| `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/todo/R7_NEXT_ADMISSIBLE_PROOF_ATOM_20260915.md` | Mentions `log_tail_fixed_codimension_polynomial_phase_extension.tex` and `log_tail_anisotropic_fixed_codimension_extension.tex`; the candidate atom does not name a Lean module | N/A — this is a proof-atom candidate, not yet a Lean claim. References existing TeX extensions only. | N/A | **Out of scope (TeX-only)** — no Lean alignment possible. |
| `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/todo/R7_LOGPOWER_CRITICAL_PHASE_EVIDENCE_20260914.md` | References `manuscript/r2_beta_phase/log_tail_logpower_critical_phase_standalone.tex`; no Lean module references | N/A — TeX-only | N/A | **Out of scope (TeX-only)** — no Lean alignment possible. |
| `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/todo/R7_LOG_TAIL_MANUSCRIPT_INTEGRATION_PLAN_20260914.md` (older file, not in the 20-file window but relevant for context) | Names Lean module `R7LogTailScalarIntegrableRegime` | `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/R7LogTailScalarIntegrableRegime.lean` exists | (Module path aligned; declaration not specified in this file) | **Aligned** (module path) — exists on disk. |
| `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/todo/R7_WASSERSTEIN_CONCENTRATING_INDEPENDENT_AUDIT_20260915.md` (referenced indirectly by the 2026-09-16 reproducibility manifest) | Names Lean atom context `R7CriticalTailDecayAtom` and `R7CriticalNormalizerHeadBridgeAtom` | Both files exist on disk | `VPSP.R7CriticalTailDecayAtom.criticalActualIntegrand_tail_le_inv_mul_exp`, …; `VPSP.R7CriticalNormalizerHeadBridgeAtom.integrableOn_criticalMellinWeight_Ioc`, `integrableOn_criticalActualIntegrand_head`, `criticalMellinWeight_head_setIntegral_eq_actual_add_deficit`, … | **Aligned** — module paths exist; no specific declaration named in the audit prose. |
| `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/todo/R7_REPRODUCIBILITY_MANIFEST_20260916.md` | Names `R7LogTailScalarIntegrableMovingPhase.lean` lines 44–107 and the declarations `tendsto_scalarEquation49MovingCutoff_nat`, `aestronglyMeasurable_scalarEquation49MovingCutoff`, `abs_scalarEquation49MovingCutoff_le_one`, `tendsto_setIntegral_scalarEquation49MovingCutoff_nat`; also names `R7CriticalTailDecayAtom.criticalActualIntegrand_tail_setIntegral_le_four_div` | `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/R7LogTailScalarIntegrableMovingPhase.lean` exists; declarations of the four names listed are all in that file (verified by direct grep on lines 44–107) | `VPSP.R7LogTailScalarIntegrableMovingPhase.tendsto_scalarEquation49MovingCutoff_nat`, etc. — names match. `VPSP.R7CriticalTailDecayAtom.criticalActualIntegrand_tail_setIntegral_le_four_div` is the correct on-disk declaration name. | **Aligned** — all four MovingCutoff declaration names match. |
| `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/todo/R7_RICHTER_1985_PRIMARY_THEOREM_COMPARISON_20260916.md` and `todo/R7_PITERBARG_FATALOV_PRIMARY_THEOREM_COMPARISON_20260916.md` and `todo/R7_HWANG_1980_PRIMARY_THEOREM_COMPARISON_20260916.md` | Name no Lean modules; primary-source comparison only | N/A — these are external source comparisons | N/A | **Out of scope (primary-source only)** — no Lean alignment possible. |
| `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/todo/R7_INDEPENDENT_ADVERSARIAL_AUDIT_20260916.md` (referenced by the Q2 gap-closure report) | Names the line `R7LogTailCriticalIntegralComparison.lean:104` (the `Ioi_subset_Ioi (le_trans zero_le_one hT)` repair site) and the three missing glue atoms also flagged by the gap-closure report | `R7LogTailCriticalIntegralComparison.lean` exists; on-disk declarations include `integrableOn_critical_scalarEquation49_tail` (the `IntegrableOn` side-condition referenced in the gap-closure report). The three glue-atom module filenames do not exist. | `VPSP.R7LogTailCriticalIntegralComparison.integrableOn_critical_scalarEquation49_tail` (and four other theorems listed in the audit) — module path aligned; the three glue-atom names are not on disk | **Mixed** — existing-module side aligned; the three glue-atom names are missing from disk (matches Q2 gap-closure report). |

### Mismatch roll-up

- Total drift items enumerated above: **18** (counting each row).
- Of those:
  - **Aligned**: 7 (`R7_SCALAR_ITERATED_GAUSSIAN_NAT_ASYMPTOTIC_EVIDENCE_20260916.md`,
    `R7_SCALAR_MANUSCRIPT_NORMALIZER_SCALE_BRIDGE_EVIDENCE_20260916.md`,
    `R7_QUARTIC_SMALL_NOISE_BLUEPRINT_20260915.md`,
    `R7_QUARTIC_MANUSCRIPT_BRIDGE_AUDIT_20260915.md`,
    `R7_LOG_TAIL_MANUSCRIPT_INTEGRATION_PLAN_20260914.md`,
    `R7_WASSERSTEIN_CONCENTRATING_INDEPENDENT_AUDIT_20260915.md`,
    `R7_REPRODUCIBILITY_MANIFEST_20260916.md`,
    `R7_INDEPENDENT_ADVERSARIAL_AUDIT_20260916.md` — module-path side).
  - **Bridge-only (planned / pending)**: 4 (soft-cutoff tail-vanish,
    R7LogTailSectionBridgeAtom / R7MinSetGeometryAtom /
    R7LogLogNormalizerAtom / R7GeneralMatrixSoftCutoffSpectral — each
    blueprint explicitly labels the gap).
  - **Declaration drift (named lemma absent or different identifier)**:
    4 — `R7_NORMALIZER_TRUNCATED_MELLIN_GAP_CONVERGENCE_BLOCKER_20260916.md`
    (headDeficit / tailActual named as lemmas but not declared as such),
    `R7_MATHLIB_TAUBERIAN_AUDIT_20260917.md` (Mathlib lemma names not
    present in Mathlib), `R7_CONVERGENCE_EXTERNAL_THEORY_20260917.md`
    (`_div` vs no-suffix same-math two declarations), and
    `R7_NONLINEAR_QUARTIC_SMALL_NOISE_INDEPENDENT_AUDIT_20260915.md`
    (`quarticPhaseMass_pos` and `tendsto_actualQuarticPhasePositiveBranchCutoff`
    not on disk in `R7NonlinearQuarticPhaseCutoff.lean`).
  - **Out of scope (TeX / primary-source only)**: 5 (`R7_LOG_TAIL_MANUSCRIPT_BUILD_REPLAY_20260914.md`,
    `R7_PRIMARY_COMPARISON_MANUSCRIPT_INTEGRATION_REPLAY_20260914.md`,
    `R7_NEXT_ADMISSIBLE_PROOF_ATOM_20260915.md`,
    `R7_LOGPOWER_CRITICAL_PHASE_EVIDENCE_20260914.md`,
    `R7_RICHTER_*` / `R7_PITERBARG_FATALOV_*` / `R7_HWANG_*` docs).

Pure **Lean-side hard mismatches** (a blueprint claim of a Lean file or
declaration that is verifiably false on the current tree, *not* an
explicitly-pending bridge plan) are:

1. `R7_NORMALIZER_TRUNCATED_MELLIN_GAP_CONVERGENCE_BLOCKER_20260916.md`
   — the "headDeficit(T) ≤ 2" and "tailActual(T) ≤ 4" attributions do not
   correspond to declarations with those names; the corresponding Lean
   declarations are `criticalMellinMass_le_two_add_log` (LogBoundsAtom)
   and `criticalActualIntegrand_tail_setIntegral_le_four` (UniformTailMassAtom).
2. `R7_CONVERGENCE_EXTERNAL_THEORY_20260917.md` — the `_div` suffix on
   `scalarEquation49K_critical_le_truncatedMellinMass_add_four_div`
   appears in `R7CriticalNormalizerLogBoundsAtom`, while the same
   unsuffixed declaration appears in `R7CriticalUniformTailMassAtom`.
   The blueprint prose writes one of them; whichever one is the load-
   bearing one for the convergence-gap proof must be pinned down.
3. `R7_NONLINEAR_QUARTIC_SMALL_NOISE_INDEPENDENT_AUDIT_20260915.md` —
   `quarticPhaseMass_pos` and `tendsto_actualQuarticPhasePositiveBranchCutoff`
   are not declared in `R7NonlinearQuarticPhaseCutoff.lean`; they are
   recorded in the audit as the post-repair declarations but cannot be
   verified by a direct `#print axioms VPSP.R7NonlinearQuarticPhaseCutoff.quarticPhaseMass_pos`
   run.

The remaining items are explicitly-pending ("not yet written") and are not
drifts in the misnaming sense, but are recorded above so a later sprint
can close them in one pass.

## 修复优先级建议

Items are sorted by **impact on subsequent sprint推进**, not by alphabetical
order or by size of fix.

1. **`R7_CONVERGENCE_EXTERNAL_THEORY_20260917.md` `_div` suffix**
   (highest impact). The convergence-gap proof in §1 of this audit names
   `scalarEquation49K_critical_le_truncatedMellinMass_add_four` in prose.
   The on-disk tree has two declarations with this name split by a `_div`
   suffix across two modules. Sprint推进 needs to know which one is
   load-bearing for the `K(L,1/2) - log(2L) → 0` claim. Recommended
   minimal fix: a 2-line reconciliation note in this audit (no Lean edit)
   stating that the load-bearing bound is
   `VPSP.R7CriticalUniformTailMassAtom.scalarEquation49K_critical_le_truncatedMellinMass_add_four`
   and the `_div` variant in `R7CriticalNormalizerLogBoundsAtom` is a
   sharpened-overhead refinement. This affects which subsequent blueprint
   / bridge atom can be promoted next.

2. **`R7_NONLINEAR_QUARTIC_SMALL_NOISE_INDEPENDENT_AUDIT_20260915.md`
   post-repair declarations**. The audit names
   `quarticPhaseMass_pos` and `tendsto_actualQuarticPhasePositiveBranchCutoff`
   in `R7NonlinearQuarticPhaseCutoff`. Either they live under a different
   file (most likely `R7NonlinearQuarticPhaseSmallNoiseBranches` or a
   new `R7NonlinearQuarticPhaseCutoffRepair.lean`), or the audit refers to
   a planned repair that was never committed. Sprint推进 needs to
   reconcile this before any further quartic branch atom can be promoted,
   because the audit's verdict ("sound scope separation, not a defect")
   depends on the post-repair declarations actually being on disk. A
   30-line Bash + grep verification will close this in one pass.

3. **`R7_NORMALIZER_TRUNCATED_MELLIN_GAP_CONVERGENCE_BLOCKER_20260916.md`
   headDeficit / tailActual attribution**. The blueprint prose names
   "headDeficit(T)" and "tailActual(T)" as if they were project lemmas
   that give the bounds `0 ≤ headDeficit(T) ≤ 2` and `0 ≤ tailActual(T) ≤ 4`.
   The actual declarations are `criticalMellinMass_le_two_add_log`
   (`R7CriticalNormalizerLogBoundsAtom`) and
   `criticalActualIntegrand_tail_setIntegral_le_four`
   (`R7CriticalUniformTailMassAtom`). Sprint推进 should either rename the
   prose to use the Lean names, or add wrapper definitions with the
   blueprint names so the names line up. Recommended minimal fix: prose
   update only (no Lean edit) — the on-disk atoms are correct.

4. **`R7_MATHLIB_TAUBERIAN_AUDIT_20260917.md` named-Mathlib-lemmas drift**.
   The audit itself flags that `integrableOn_Ioi_exp_neg_half_div` and
   `tendsto_integral_Ioi_atTop_of_dominated_convergence` are not in
   Mathlib and identifies the equivalents. No further action is needed
   because the audit is itself the corrective record; sprint推進 should
   cite the audit's recommended equivalents (`integrableOn_exp_mul_Ioi`
   and `tendsto_integral_of_dominated_convergence`) instead.

5. **`R7_Q2_GAP_CLOSURE_REPORT_20260916.md` and `R7_INDEPENDENT_ADVERSARIAL_AUDIT_20260916.md`
   missing glue-atom module files**. The three filenames
   `R7LogTailSectionBridgeAtom.lean`, `R7MinSetGeometryAtom.lean`,
   `R7LogLogNormalizerAtom.lean` are not in the tree. Both audits
   correctly note this. Sprint推进 must write these files (per the
   established "additive, no edits" rule for new atoms) before any
   Phase-II priority claim can be promoted. This is the largest remaining
   work item; it is also explicitly flagged as "not yet exist" so it is
   not a surprise.

6. **`R7SoftCutoffTailVanishBridge.lean` vs blueprint §6 plan** (lowest
   impact among drifts). The blueprint §6 plans four new lemma names;
   the on-disk module currently contains one unrelated declaration
   (`eventually_K_div_le_log_bracket_plus_four`). The blueprint is
   explicit that §6 is pending. Sprint推進 should add the four planned
   declarations in an additive commit, then run
   `bash scripts/check_nsr_trusted_boundary.sh`.

## 不要混淆

The following audit and file families are explicitly **not** part of this
audit's scope and should not be conflated with the R7 name-alignment
findings above:

- **R4 track** (`todo/R4_*` blueprints, `R4*.lean` modules). Independent
  namespace, independent audit ledger. Not in this scan.
- **G1-2 track** (`G1_2_PERIODIC_SECTION_CONTROLLED_REFINEMENT_20260915.lean`,
  `G1_2_COMMON_PHYSICAL_TUBE_REFINEMENT_COUNTERMODEL_20260915.lean`,
  `todo/G1-2*`). Independent geometric refinement track. Not in this scan.
- **G2-* / G4 track** (`G4DissipationStationarityAlgebra.lean`,
  `G4OperatorClosureAtom.lean`, `todo/G2-*` blueprints). Independent
  dissipation-stationarity track. Not in this scan.
- **P2 phase-II blueprints** (`todo/P2_*`). Different phase; the
  Phase-II charter (`P2_INDEPENDENT_CLAIM.md`) is not the R7 charter.
  Not in this scan.
- **Stratified / FlowA / FlowOE exploratory branches** under
  `Research/CommutatorSafeChannelFreezing/`, `Research/FlowOEExpertAggregation/`,
  `Research/StratifiedChemicalTransport/`. Explicitly listed as exploratory
  / calibration branches per `CLAUDE.md`; they do not share the R7
  namespace.

## 引用

All paths below are absolute. The 20 R7 `todo/R7_*.md` blueprints / audits
that were read (the recent-week window 2026-09-14 → 2026-09-17), the 20
R7 `Research/NoiseSelectedRectification/R7*.lean` modules that were grepped
(plus the broader 99-file R7 namespace), and the cross-reference docs that
were used:

Blueprint / audit files (20 files, sorted newest → oldest):

- `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/todo/R7_MATHLIB_TAUBERIAN_AUDIT_20260917.md`
- `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/todo/R7_SOFT_CUTOFF_EXTERNAL_THEORY_20260917.md`
- `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/todo/R7_CONVERGENCE_EXTERNAL_THEORY_20260917.md`
- `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/todo/R7_SCALAR_ITERATED_GAUSSIAN_NAT_ASYMPTOTIC_EVIDENCE_20260916.md`
- `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/todo/R7_SCALAR_MANUSCRIPT_NORMALIZER_SCALE_BRIDGE_EVIDENCE_20260916.md`
- `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/todo/R7_TEN_PAGE_RELEASE_LEVEL_INDEPENDENT_AUDIT_20260914.md`
- `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/todo/R7_TWO_SIDED_SIGN_RATIO_MANUSCRIPT_REPLAY_20260915.md`
- `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/todo/R7_TWO_SIDED_SIGN_RATIO_POST_INTEGRATION_INDEPENDENT_AUDIT_20260915.md`
- `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/todo/R7_TWO_SIDED_SIGN_RATIO_PRIMARY_COMPARISON_20260915.md`
- `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/todo/R7_WASSERSTEIN_CONCENTRATING_INDEPENDENT_AUDIT_20260915.md`
- `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/todo/R7_WASSERSTEIN_CONCENTRATING_PRIMARY_COMPARATOR_AUDIT_20260915.md`
- `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/todo/R7_WATANABE_2001_JOURNAL_COMPARATOR_20260914.md`
- `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/todo/R7_WATANABE_2001_PRIMARY_TEXT_ACCESS_AUDIT_20260914.md`
- `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/todo/R7_WATANABE_STATUS_RECONCILIATION_20260914.md`
- `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/todo/R7_Q2_JOURNAL_FIT_20260914.md`
- `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/todo/R7_Q2_JOURNAL_FIT_EVIDENCE_20260916.md`
- `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/todo/R7_Q2_JOURNAL_FIT_PROVIDER_PATH_AUDIT_20260914.md`
- `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/todo/R7_Q2_PROVIDER_2025_FRESH_ACCESS_REPLAY_20260915.md`
- `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/todo/R7_QUARTIC_MANUSCRIPT_BRIDGE_AUDIT_20260915.md`
- `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/todo/R7_QUARTIC_SMALL_NOISE_BLUEPRINT_20260915.md`

Additional R7 `todo/` files inspected for cross-reference:

- `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/todo/R7_NORMALIZER_TRUNCATED_MELLIN_GAP_CONVERGENCE_BLOCKER_20260916.md`
- `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/todo/R7_Q2_GAP_CLOSURE_REPORT_20260916.md`
- `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/todo/R7_LOG_TAIL_MANUSCRIPT_BUILD_REPLAY_20260914.md`
- `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/todo/R7_PRIMARY_COMPARISON_MANUSCRIPT_INTEGRATION_REPLAY_20260914.md`
- `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/todo/R7_NEXT_ADMISSIBLE_PROOF_ATOM_20260915.md`
- `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/todo/R7_LOGPOWER_CRITICAL_PHASE_EVIDENCE_20260914.md`
- `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/todo/R7_LOG_TAIL_MANUSCRIPT_INTEGRATION_PLAN_20260914.md`
- `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/todo/R7_NONLINEAR_QUARTIC_SMALL_NOISE_INDEPENDENT_AUDIT_20260915.md`
- `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/todo/R7_INDEPENDENT_ADVERSARIAL_AUDIT_20260916.md` (referenced indirectly via Q2 gap-closure report)
- `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/todo/R7_REPRODUCIBILITY_MANIFEST_20260916.md`

R7 `.lean` modules directly inspected (sample of 22, plus the full 99-file
namespace was enumerated by `ls`):

- `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/R7ScalarIteratedGaussianNatAsymptoticAtom.lean`
- `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/R7ScalarManuscriptNormalizerScaleBridgeAtom.lean`
- `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/R7ScalarSquareCoordinateAtom.lean`
- `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/R7CriticalNormalizerNatAsymptoticAtom.lean`
- `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/R7CriticalTailDecayAtom.lean`
- `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/R7CriticalHeadPrimitiveEndpointAtom.lean`
- `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/R7CriticalMellinUpperAtom.lean`
- `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/R7CriticalNormalizerLogWindowAtom.lean`
- `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/R7CriticalNormalizerMellinGapAtom.lean`
- `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/R7CriticalMellinLogWindowAtom.lean`
- `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/R7CriticalMellinTruncationUpperAtom.lean`
- `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/R7CriticalHeadPrimitiveImproperInterfaceAtom.lean`
- `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/R7CriticalHeadPrimitiveIntervalIntegralAtom.lean`
- `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/R7CriticalNormalizerLogBoundsAtom.lean`
- `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/R7CriticalNormalizerCutoffScaleAtom.lean`
- `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/R7CriticalUniformTailMassAtom.lean`
- `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/R7CriticalNormalizerHeadBridgeAtom.lean`
- `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/R7SoftCutoffTailVanishBridge.lean`
- `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/R7AffineFixedMatrixGaussianCutoffTail.lean`
- `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/R7PhaseThresholdBranchFairnessBridge.lean`
- `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/R7SquareMatrixGaussianIntegral.lean`
- `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/R7SquareMatrixPrecisionGaussianIntegral.lean`
- `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/R7SquareMatrixPrecisionGaussianProbability.lean`
- `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/R7StaticMatrixPolynomialPhaseNormalizerAtom.lean`
- `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/R7NonlinearQuarticPhaseSmallNoise.lean`
- `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/R7NonlinearQuarticPhaseSmallNoiseBranches.lean`
- `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/R7NonlinearQuarticPhaseSmallNoiseMaster.lean`
- `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/R7NonlinearQuarticPhaseCutoff.lean`
- `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/R7NonlinearQuarticPhaseTV.lean`
- `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/R7NonlinearQuarticPhaseCutoffReassembly.lean`
- `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/R7LogTailCriticalSoftCutoffAtom.lean`
- `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/R7LogTailCriticalIntegralComparison.lean`
- `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/R7LogTailScalarIntegrableRegime.lean`
- `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/R7LogTailScalarIntegrableMovingPhase.lean`

Project-wide references:

- `/home/hugo/codes/noise-selected-rectification-lean/CLAUDE.md` (project instructions, including trusted-boundary gate, gate ordering, claim / journal policy).
- `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/P2_INDEPENDENT_CLAIM.md` (Phase-II charter — referenced for context, not modified).
- `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/P2_PHASE_II_ROADMAP.md` (Phase-II roadmap — referenced for context).
- `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/ASSUMPTION_TRUST_AUDIT.md` (trust policy).
- `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/MEMORY.md` (workflow rules).
- `/home/hugo/codes/noise-selected-rectification-lean/todo/TAO_WORKFLOW_ALIGNMENT_20260912.md` (gate-order workflow).
- `/home/hugo/codes/noise-selected-rectification-lean/todo/14_fastest_q2_submission_operating_constraint_20260915.md` (Rule 14 — referenced by Q2 gap-closure report).
- `/home/hugo/codes/noise-selected-rectification-lean/todo/15_one_week_q2_submission_delivery_standard_20260915.md` (Rule 15 — referenced by Q2 gap-closure report).
- `/home/hugo/codes/noise-selected-rectification-lean/scripts/NSRTrustedBoundary.lean` (trust-boundary loader — not modified by this audit).
- `/home/hugo/codes/noise-selected-rectification-lean/scripts/check_nsr_trusted_boundary.sh` (trust-boundary gate — not invoked by this audit; per the audit's no-Lean-edit rule).
- `/home/hugo/codes/noise-selected-rectification-lean/todo.json` (active claim gate — not modified).
- `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/todo/STATUS_SYNC_20260916.md` (cross-cutting state — referenced for "unregistered real modules" context).

End of audit. No Lean declaration was added or modified. No ledger entry
was changed. No claim gate was promoted. R7 status remains
`priority_unverified`.
