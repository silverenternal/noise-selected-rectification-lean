# R7 fastest Q2 plan — 2026-09-16

**Scope.** Excludes the submitted JMAA Phase-I profile calibration
(Phase-I closed result, `manuscript/en/main.tex` rendered, mirror at
`submission_package/NoiseSelectedRectification_EN.pdf`). Covers only the
post-JMAA R7 lead and its closest-priority auxiliary bridges.

**Status of the route.** R7 is a 96-module / 368-theorem / 9,769-LOC
formalization of fixed finite-codimension polynomial and matrix phase
Gaussian tails, with a 24-derivative-file LaTeX manuscript at
`manuscript/r2_beta_phase/log_tail_main.tex`. Every recent atom carries
the project marker `priority_unverified`; the route is not yet
submission-ready under the 5 achieved-label conditions in
`14_fastest_q2_submission_operating_constraint_20260915.md`.

This document supersedes nothing in `00_05_CURRENT_GATE_RECONCILIATION_20260914.md`,
`15_one_week_q2_submission_delivery_standard_20260915.md`, or the
controlling one-week admission rule. It records the fastest feasible
order in which the 5 admission items can be discharged for the R7 lead.

## Goal

Submit one closed R7 paper to a Q2-tier probability/analysis journal
(*Bernoulli* / *Stochastic Processes and their Applications* /
*Journal of Mathematical Analysis and Applications* / *Electronic Journal
of Probability* / *Acta Mathematica Sinica (English Series)* candidate
pool) before the next 6-week horizon. **Do not** record a specific
quartile as a project fact; choose the journal after the proof chain
closes and the current-year CAS journal ranking is verified.

## Phase-by-phase work plan (the fastest honest order)

### Phase A — Mathematical closure (priority 1)

**A1. Moving-phase convergence + sharp log 4 constant.**
- File: `Research/NoiseSelectedRectification/R7LogTailCriticalIntegralComparison.lean`
  has a compile-time mismatch at line 104 (`Ioi_subset_Ioi` argument
  direction; `hT : 1 ≤ T` should chain `Ioi T ⊆ Ioi 1` not the reverse).
  Fix is local; the underlying DCT machinery in
  `R7LogTailScalarIntegrableRegime.lean` and
  `R7CriticalNormalizerConvergenceAtom.lean` (registered today) is
  sufficient.
- File: `Research/NoiseSelectedRectification/R7LogTailScalarBetaEvaluation.lean`
  needs the Beta-value identification: `∫₀^∞ t^(-1/2) exp(-t/4) dt = 2√π`
  (Mathlib `Analysis.SpecialFunctions.Beta.Basic`), or whichever
  Beta-form value the manuscript states. If Mathlib is missing the
  needed gamma/beta evaluation, document `beta_blocked_on_mathlib`
  and stop; do NOT introduce `sorry` / `axiom`.
- File: `Research/NoiseSelectedRectification/R7CriticalMellinExactConstantAtom.lean`
  already declares `criticalMellinRemainderPrimitive`; the constant
  identification step (identifying the integral value with `log 4`)
  is a one-lemma extension once Beta evaluation is in place.

**A2. Register the new declarations.** After A1 closes, add
`R7LogTailCriticalIntegralComparison` and (if its declaration surface
changes) `R7LogTailScalarBetaEvaluation` to
`scripts/NSRTrustedBoundary.lean` import + requiredModule + requiredName
arrays. Re-run `scripts/check_nsr_trusted_boundary.sh` and confirm
zero `sorryAx` / `opaque`.

**Exit condition for Phase A.** `bash scripts/check_nsr_trusted_boundary.sh`
prints `NSR trusted-boundary check passed` and the new module's
declarations all report axiom closure `{propext, Classical.choice,
Quot.sound}` only.

### Phase B — Primary-source comparison (priority 2)

For each of Hwang 1980, Piterbarg-Fatalov 1995, Richter 1985:

**B1.** Web-search for the primary theorem page (DOI / MathNet /
Wayback / journal archive). If reachable, extract verbatim theorem
statement and hypothesis list.

**B2.** If `source_limited`, attempt secondary recovery: MathSciNet
review, citing-paper's verbatim quotation, the project's existing
`R7_HWANG_1980_*` / `R7_PITERBARG_FATALOV_*` / `R7_RICHTER_*` audit
files. Mark `source_limited` honestly if no primary text is recovered.

**B3.** Write the non-subsumption analysis: line-by-line hypothesis and
conclusion comparison with the R7 theorem scope. Verdict is one of
`non-including at displayed scope` / `R7 strictly stronger` /
`R7 strictly weaker` / `non-comparable` / `source_limited`.

**Existing comparator coverage as of 2026-09-16:**
- Hwang 1980: 7 files in `todo/R7_HWANG_1980_*.md` (recoveries +
  audits), primary PDF status varies
- Piterbarg-Fatalov 1995: 2 files, one bounded
- Richter 1985: 2 files, source not source_limited per recent audit
- Ievlev stratified Laplace: 3 files, primary text not verified
- Léger-Vialard geometric Laplace: 1 file (the original comparator)
- Watanabe 2001 journal: 1 file (`R7_WATANABE_2001_JOURNAL_COMPARATOR_20260914.md`)

**Existing fresh recoveries as of today:**
- `todo/R7_HWANG_1980_PRIMARY_THEOREM_COMPARISON_20260916.md`
- `todo/R7_PITERBARG_FATALOV_PRIMARY_THEOREM_COMPARISON_20260916.md`
- `todo/R7_RICHTER_1985_PRIMARY_THEOREM_COMPARISON_20260916.md`

**Exit condition for Phase B.** Each of the three comparators has a
`PRIMARY_*` file marked either as `non-including at displayed scope`
(with verbatim or structural theorem statement) or as `source_limited`
(with secondary-recovery evidence).

### Phase C — Manuscript integration (priority 3)

**C1.** Read all 24 derivative `.tex` files under
`manuscript/r2_beta_phase/`. Confirm every one of the 13 R7 inputs
listed in `00_05_GATE_AUDIT2_20260915_2115.md` (and re-sted in the
appendix-replay audit) is cited in the manuscript with its Lean file
path.

**C2.** Add missing sections: title-page updated, abstract reflecting
the closed Phase A results, prior-art positioning paragraph, appendix
listing the full set of `VPSP.*` declarations proved.

**C3.** Render `log_tail_main.pdf` and run a two-pass build to confirm
no broken `\ref` / `\cite`.

**Exit condition for Phase C.** `R7_MANUSCRIPT_INTEGRATION_STATUS_20260916.md`
is re-readable and reports "manuscript-grade" rather than "partial".

### Phase D — Independent adversarial audit (priority 4)

**D1.** Pick the 5 most-recent R7 atom files (post 2026-09-15) and
audit each for: (a) any non-trivial gap between the proof sketch in
the markdown and the Lean code, (b) any missing hypothesis in the
public statement, (c) any Lean identifier that should be added for
the closed chain to be honest.

**D2.** Write `todo/R7_INDEPENDENT_ADVERSARIAL_AUDIT_20260916.md` with
per-input verdict: `clean` / `gap: <one-line description>`. Overall
verdict: `manuscript-grade` / `needs-revision` / `needs-major-work`.

**Exit condition for Phase D.** Overall verdict `manuscript-grade` OR
every flagged gap has a Lean identifier to discharge it.

### Phase E — Dated reproducible build (priority 5)

**E1.** Run the full audit:
```
TMPDIR=/tmp bash scripts/check_nsr_trusted_boundary.sh
git rev-parse HEAD
python3 scripts/NSRAuditCoverage_S --output todo/NN_S_AUDIT_COVERAGE_SNAPSHOT_post_R7_close.json
```

**E2.** Write `todo/R7_REPRODUCIBILITY_MANIFEST_20260916.md` with
date, git status, exit code, axiom closure counts, coverage snapshot
fields, list of every `*_EVIDENCE_*.md` and `*_AUDIT_*.md` produced in
this run, and an explicit "DOES NOT certify" disclaimer.

**Exit condition for Phase E.** Gate passes (exit 0), axiom closure
remains `{propext, Classical.choice, Quot.sound}`, snapshot files
written to `todo/`.

### Phase F — Journal selection and submission

**F1.** Verify current-year 中科院分区 for the 5 candidate journals above.
Choose 2–3 backup targets and 1 primary. Do NOT record a specific Q-rank
in any project file; cite the verification source inline in the
cover letter only.

**F2.** Submit.

## Order of priority (matching `15_*` and `00_05_GATE_AUDIT2_20260915_2115.md`)

| Priority | Item | Phase | State on 2026-09-16 |
|---|---| --- | --- |
| 1 | R7 scalar integrable branch: Beta value identification | A | in-progress code, blocked on Mathlib `Beta` |
| 2 | R7 critical branch: quantified improper-integral `K = log(1+T)+O(1)` closure | A | line-104 blocker; convergence atom just registered; sharp log 4 still unproven |
| 3 | R7 arbitrary fixed-matrix cutoff: register `R7GeneralMatrixSoftCutoffSpectral` and bridge to manuscript (50) constants | A2 + C2 | module standalone-compiling; not registered |
| 4 | R4 fallback: independent adversarial audit | D | pending |
| 5 | For R7/R4, recover readable primary theorem page for closest comparator or record boundedly source-limited retirement; verify current-year journal evidence | B + F1 | in-progress |

## Auxiliary branches (do not promote unless a parent R7 gap requires)

- `Research/CommutatorSafeChannelFreezing/` (96 theorems): maximal
  QFUS statement is explicitly retired in `BLUEPRINT.md`; only the
  local codimension-one case has 1990s backing. Do not promote.
- `Research/FlowOEExpertAggregation/` (108 theorems, SBVC
  counterexample-first): produces counterexamples, not positive
  results. Not suitable for a positive-result paper.
- `Research/StratifiedChemicalTransport/` (83 theorems): the universal
  statement was retired. Working dichotomy is a finite-regime
  dichotomy. Suitable only as a self-contained scoped note, not a Q2
  lead paper.
- `FlowA/` (103 theorems): architecture-contract proofs only, not a
  mathematical submission route.

## What this plan explicitly does not claim

- It does not claim that the R7 result is "first" or "highly original"
  in the historical sense. The novelty comparison runs in Phase B's
  non-subsumption analysis; its verdict is one of `non-including`,
  `R7 strictly stronger`, etc., and is recorded in
  `R7_*_PRIMARY_THEOREM_COMPARISON_20260916.md`.
- It does not claim Q2 suitability before Phase A–E close.
- It does not claim that the gate's `priority_unverified` marker
  changes. `priority_unverified` stays until every one of the
  5 admission items in `14_fastest_q2_submission_operating_constraint_20260915.md`
  is honestly satisfied.

## Reasonable calendar (one formalist, sequential, with no parallel subagents)

- Phase A (math closure): 5–10 working days
- Phase B (primary-source): 3–7 working days
- Phase C (manuscript): 2–4 working days
- Phase D (audit): 3–5 working days
- Phase E (reproducible build): 1 working day
- Phase F (submission): 1–2 working days
- **Total: ~3–4 weeks** to a defensible submission, conditional on
  Phase A closing without further R7 main-chain gaps.

If Phase A reveals that Beta evaluation is genuinely blocked on
Mathlib coverage, fall back to a scoped-exact-family paper (no
Beta identification, just the leading-ratio K/log n → 1 result +
matrix extension), which lands as a shorter letter in
*Statistics & Probability Letters* (Q3 in CAS) — but that is a
sub-Q2 fallback, not the target.