# R7 manuscript integration status (2026-09-16)

Status: **partial integration; not submission-ready.** This note
consolidates the existing R7 manuscript drafts under
`manuscript/r2_beta_phase/`, audits them against the thirteen R7 input
sections cited in
`todo/R7_RICHTER_1985_POST_INTEGRATION_INDEPENDENT_AUDIT_20260914.md` and
`todo/00_05_GATE_AUDIT2_20260915_2115.md`, and records one new appendix
draft plus the still-open gaps. It does **not** change a gate, the
shared ledger, the `priority_unverified` status, or any submission
readiness claim.

## A. Existing drafts (file, section, status, gaps)

| File | Section / role | Status | Gap |
| --- | --- | --- | --- |
| `manuscript/r2_beta_phase/log_tail_main.tex` | title, abstract, problem and scope, primary-source comparison status, reproducibility paragraph, bibliography (15 entries) | present; compiles via two `pdflatex` passes | lacks a Lean artifact appendix; does not name any R7 Lean module by file path |
| `manuscript/r2_beta_phase/log_tail_section.tex` | sec. `log-tail` -- the main theorem (three-regime classification) and the core proof | present; integrable, critical, supercritical regimes each have a heading | proof of the critical `K = log(1+T_L)+O(1)` bound is incomplete at line 104 of `R7LogTailCriticalIntegralComparison.lean` (`Ioi_subset_Ioi` side-condition failure); no Lean citation |
| `manuscript/r2_beta_phase/log_tail_supercritical_microscopic_extension.tex` | supercritical microscopic joint-TV proposition | present; standalone | no Lean citation |
| `manuscript/r2_beta_phase/log_tail_bounded_coefficient_stability_extension.tex` | bounded Borel normal coefficient (supercritical) | present; standalone | no Lean citation; exact mass identity must be registered |
| `manuscript/r2_beta_phase/log_tail_critical_asymmetric_tails_extension.tex` | asymmetric normal coefficient at criticality | present; standalone | no Lean citation |
| `manuscript/r2_beta_phase/log_tail_logpower_critical_phase_extension.tex` | log-power critical-phase extension | present; standalone | no Lean citation |
| `manuscript/r2_beta_phase/log_tail_logpower_asymmetric_coefficient_extension.tex` | log-power asymmetric normal coefficient | present; standalone | no Lean citation |
| `manuscript/r2_beta_phase/log_tail_coefficient_oscillation_boundary_extension.tex` | sharp boundary counterexample | present; standalone | no Lean citation |
| `manuscript/r2_beta_phase/log_tail_two_sided_sign_ratio_criterion_extension.tex` | two-sided cumulative-mass criterion | present; standalone | no Lean citation |
| `manuscript/r2_beta_phase/log_tail_codimension_two_escape_extension.tex` | sec. `fixed-codimension` -- fixed-codimension Gaussian escape family | present; standalone | no Lean citation |
| `manuscript/r2_beta_phase/log_tail_anisotropic_fixed_codimension_extension.tex` | anisotropic fixed-codimension extension (constant-coefficient branch) | present; standalone | no Lean citation |
| `manuscript/r2_beta_phase/log_tail_fixed_codimension_polynomial_phase_extension.tex` | polynomial phase transition at fixed codimension | present; standalone | one-line Lean citation missing |
| `manuscript/r2_beta_phase/log_tail_fixed_matrix_polynomial_phase_extension.tex` | static matrix polynomial phase law | present; standalone | one-line Lean citation missing |
| `manuscript/r2_beta_phase/log_tail_branch_fixed_matrix_polynomial_phase_extension.tex` | branch-dependent static matrix polynomial phase law | present; standalone | one-line Lean citation missing |
| `manuscript/r2_beta_phase/log_tail_section_blueprint.tex` | historical proof blueprint | present; superseded by `log_tail_section.tex` | not used in the active main file; should not be re-inserted |
| `manuscript/r2_beta_phase/main.tex` | literal-beta calibration draft (separate) | present; compiles | reads as a separate retained draft; not the active R7 manuscript |
| `manuscript/r2_beta_phase/log_tail_abstract_cutoff_scale_extension.tex` | abstract two-sided cutoff-scale criterion | present; standalone | contains the only contextual "R7" mention (`H=H_eta`, `h=w_eta`) |
| `manuscript/submission_package/NoiseSelectedRectification_EN.md` | JMAA-family English mirror (unrelated to R7) | present; separate | not part of the R7 manuscript package |
| `manuscript/submission_package/NoiseSelectedRectification_ZH.md` | JMAA-family Chinese mirror (unrelated to R7) | present; separate | not part of the R7 manuscript package |
| `manuscript/submission_package/JMAA_REFERENCE_EXPANSION_25.md` | JMAA reference expansion (unrelated to R7) | present; separate | not part of the R7 manuscript package |
| `manuscript/supplementary/AUXILIARY_CALIBRATIONS.md` | P1-family auxiliary calibrations (unrelated to R7) | present; separate | explicitly states "not part of the JMAA main manuscript"; R7 has no dedicated supplementary |

## B. New sections drafted in this run

| File | Scope | Status |
| --- | --- | --- |
| `manuscript/r2_beta_phase/log_tail_appendix.tex` | Lean 4 artifact list and reproducible build manifest: trust-boundary snapshot line, per-input R7 Lean module map for all thirteen `\input` sections, reproducible build commands, explicit out-of-scope formalization list | **newly drafted in this run;** cross-referenced from `log_tail_main.tex` after the last `\input` of the thirteen extension files; not yet compiled (no `pdflatex` run was performed in this run; the next gate audit must verify it compiles cleanly) |

## C. Per-input R7 coverage matrix (13 R7 inputs -> cited in manuscript?)

The thirteen R7 inputs are the thirteen `\input{...}` lines of
`log_tail_main.tex`. The "Lean module cited" column records whether
`log_tail_main.tex` or any of the input files names a specific Lean
module. After this run:

| # | `\input` filename | Lean module cited (in manuscript body) | Lean file(s) currently in repo | Coverage |
| --- | --- | --- | --- | --- |
| 1 | `log_tail_section.tex` | **no** | `R7LogTailScalarEquation49Normalizer.lean`, `R7LogTailScalarIntegrableRegime.lean`, `R7LogTailScalarPhaseFactorization.lean`, `R7LogTailScalarGaussianNormalizer.lean`, `R7LogTailScalarBetaEvaluation.lean`, `R7LogTailScalarPhaseRootAtoms.lean`, `R7LogTailScalarEulerSubstitutionAtom.lean` | module present; **citation missing** |
| 2 | `log_tail_supercritical_microscopic_extension.tex` | **no** | `R7LogTailScalarIntegrableMovingPhase.lean` | module present; **citation missing** |
| 3 | `log_tail_bounded_coefficient_stability_extension.tex` | **no** | none located | `[TODO: cite R7BoundedCoefficientStabilityAtom]` |
| 4 | `log_tail_critical_asymmetric_tails_extension.tex` | **no** | none located | `[TODO: cite R7CriticalAsymmetricTailAtom]` |
| 5 | `log_tail_logpower_critical_phase_extension.tex` | **no** | none located | `[TODO: cite R7LogPowerCriticalPhaseAtom]` |
| 6 | `log_tail_logpower_asymmetric_coefficient_extension.tex` | **no** | none located | `[TODO: cite R7LogPowerAsymmetricCoefficientAtom]` |
| 7 | `log_tail_coefficient_oscillation_boundary_extension.tex` | **no** | none located | `[TODO: cite R7CoefficientOscillationBoundaryAtom]` |
| 8 | `log_tail_two_sided_sign_ratio_criterion_extension.tex` | **no** | none located | `[TODO: cite R7TwoSidedSignRatioAtom]` |
| 9 | `log_tail_codimension_two_escape_extension.tex` | **no** | none located | `[TODO: cite R7CodimensionTwoEscapeAtom]` |
| 10 | `log_tail_anisotropic_fixed_codimension_extension.tex` | **no** | none located | `[TODO: cite R7AnisotropicFixedCodimensionAtom]` |
| 11 | `log_tail_fixed_codimension_polynomial_phase_extension.tex` | **no** | `R7FixedCodimensionPolynomialPhaseLeanAtoms.lean` | module present; **citation missing** |
| 12 | `log_tail_fixed_matrix_polynomial_phase_extension.tex` | **no** | `R7FixedMatrixPolynomialPhaseCutoffRemainder.lean`, `R7StaticMatrixPolynomialPhaseNormalizerAtom.lean`, `R7AffineBranchFixedMatrixPhaseBridge.lean` | modules present; **citation missing** |
| 13 | `log_tail_branch_fixed_matrix_polynomial_phase_extension.tex` | **no** | `R7BranchFixedMatrixPolynomialPhaseLeanAtoms.lean` | module present; **citation missing** |

After this run, every input has a one-line reference (or explicit
`[TODO]` marker) inside the new appendix
`log_tail_appendix.tex`, but **no input has a citation in the body of
the corresponding `.tex` file**; the cross-reference is indirect via
the appendix only.

## D. Concrete next steps (what a human must still write/verify)

1. **Compile the new appendix.** Re-run the two `pdflatex` passes from
   `manuscript/r2_beta_phase` with `log_tail_appendix.tex` included;
   verify no `LaTeX Warning:`, `Citation ... undefined`, `Overfull`,
   `Underfull`, or `!` lines appear in `log_tail_main.log`. Confirm
   `pdfinfo` and `pdffonts` reports remain clean and the page count
   grows by exactly the appendix length.
2. **Replace the `[TODO]` markers.** For inputs 3, 4, 5, 6, 7, 8, 9,
   10, write or locate the corresponding Lean module (the appendix
   currently lists `[TODO: cite R7BoundedCoefficientStabilityAtom]`
   etc.) and replace the placeholder with the actual file path.
   Without this step the appendix advertises references that do not
   exist.
3. **Inline the Lean citation in input #1.** Move the seven-file
   citation out of the appendix and into `log_tail_section.tex`
   itself, so the reader does not need to flip to the appendix to
   verify the proof.
4. **Fix the critical branch.** Repair the
   `R7LogTailCriticalIntegralComparison.lean` failure at line 104
   (`Ioi_subset_Ioi` receives `1 ≤ T` where a nonnegative lower
   endpoint is required). The critical-branch proof cannot claim
   `K = log(1+T_L)+O(1)` until that compiles cleanly and is replayed
   by the trust boundary.
5. **Register the general-matrix spectral module.**
   `R7GeneralMatrixSoftCutoffSpectral.lean` standalone-compiles but is
   not in the trust-boundary imports. Add it to the trust boundary,
   replay to refresh the 11954 declaration count, and bridge its
   trace/eigenchannel estimates to manuscript (50)'s constants.
6. **Repair the printable scalar integrable atom.** Confirm that the
   actual moving scalar phase cutoff tends pointwise to one,
   instantiate the registered dominated-convergence theorem
   (`R7LogTailScalarIntegrableRegime`), and identify the limiting
   weight integral with its Beta value; then add the citation to
   `log_tail_section.tex` and remove the corresponding `[TODO]` if any
   remains.
7. **Priority gate.** The R7 priority status remains
   `priority_unverified`; a primary-source comparator for one
   reachable theorem page is still required per items 2--5 of the
   one-week admission rule. No priority, originality, Q2 fit, or
   submission claim may be added by this integration.
8. **Q2 fit evidence.** Recover dated provider/category/quartile
   evidence for any proposed Q2 journal. The current draft contains no
   such record.
9. **Publisher-format review.** Final publisher-format review
   (including figure resolution, table styling, bibliography style)
   has not been performed.

## Honest report

* **Is the manuscript now submission-ready?** **No -- partial.**
  All thirteen R7 input sections now exist as standalone `.tex` files,
  the new appendix `log_tail_appendix.tex` provides a Lean artifact
  list and reproducible build manifest, and the trust boundary plus
  coverage snapshot from 2026-09-15 are referenced. None of these
  changes closes any of the unsatisfied R7 gates.
* **Smallest remaining gap.** The critical-branch Lean comparison
  failure (`R7LogTailCriticalIntegralComparison.lean` line 104)
  prevents the proof of the critical regime of
  Theorem~\ref{thm:log-tail} from being called formal evidence.
  Independently of Lean, the priority, Q2 fit, and publisher-format
  reviews remain undone.
* **New status file path.**
  `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/todo/R7_MANUSCRIPT_INTEGRATION_STATUS_20260916.md`
* **New appendix file path.**
  `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/manuscript/r2_beta_phase/log_tail_appendix.tex`
* **Modified main file path.**
  `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/manuscript/r2_beta_phase/log_tail_main.tex`
  (one `\input{log_tail_appendix.tex}` line added immediately after the
  thirteenth input).