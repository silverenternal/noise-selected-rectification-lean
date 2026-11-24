# R7 Q2 gap-closure status report (2026-09-16)

Scope: aggregate Phase 1–5 outputs for the R7 selected exact-family lead
and record, gap by gap, the closure status, the on-disk evidence, and
the residual condition for a Q2 submission under the project's own
`14_fastest_q2_submission_operating_constraint_20260915.md` /
`15_one_week_q2_submission_delivery_standard_20260915.md` achieved-label
rules.

Phase inputs aggregated:

- **Phase 1 (inventory / gap map).** `R7_DIRECT_COMPARATOR_GAP_MAP_20260915.md`.
- **Phase 2 (moving-phase Lean attempt).** `R7LogTailScalarIntegrableMovingPhase.lean`
  and the surrounding scalar critical-regime chain
  (`R7LogTailCriticalIntegralComparison.lean`,
  `R7CriticalNormalizerHeadBridgeAtom.lean`,
  `R7CriticalTailDecayAtom.lean`,
  `R7LogTailScalarEquation49Normalizer.lean`).
- **Phase 3 (Hwang / Piterbarg-Fatalov / Richter primary-source comparisons).**
  `R7_HWANG_1980_PRIMARY_THEOREM_COMPARISON_20260916.md`,
  `R7_PITERBARG_FATALOV_PRIMARY_THEOREM_COMPARISON_20260916.md`,
  `R7_RICHTER_1985_PRIMARY_THEOREM_COMPARISON_20260916.md`.
- **Phase 4 (manuscript integration).** `R7_MANUSCRIPT_INTEGRATION_STATUS_20260916.md`
  + `manuscript/r2_beta_phase/log_tail_appendix.tex` + the 13 R7 input
  sections in `manuscript/r2_beta_phase/`.
- **Phase 5 (audit + reproducibility).** `R7_INDEPENDENT_ADVERSARIAL_AUDIT_20260916.md`,
  `R7_REPRODUCIBILITY_MANIFEST_20260916.md`,
  `todo/NSR_AUDIT_COVERAGE_SNAPSHOT_20260916.json`,
  `todo/STATUS_SYNC_20260916.md`.

Status vocabulary used in this report:

- **closed** — the gate's local evidence is present, replayed, and the
  boundary check agrees; no follow-up is owed for that gate.
- **partial** — local evidence exists; one or more boundary or
  manuscript-bridging steps are still pending.
- **open** — the gate has not been started or has no concrete artifact.
- **source_limited** — the comparator route's primary PDF cannot be
  re-fetched (Wayback timeout / WebFetch blocked) and only an earlier
  on-disk capture is available; theorem-page text is from the prior
  recovery.
- **failed** — the attempted gate was narrowed, retired, or refuted,
  and the record now says so.

## Row-by-row gap table (1–5)

| # | Gap (achieved-label rule) | Status | Evidence (file paths + audit outputs) | Remaining condition for Q2 submission |
| --- | --- | --- | --- | --- |
| 1 | **Complete scoped conventional proof with a separating example or sharp boundary** (Rule 1 of `14_*.md` / `15_*.md`). | **partial** | Phase-1 map: `R7_DIRECT_COMPARATOR_GAP_MAP_20260915.md` (rows "Exact R7 conclusion components" enumerate 5 active components, last one is the strongest joint-TV claim). Phase-2 atom: `/home/hugo/codes/noise-selected-rectification-lean/Research/NoiseSelectedRectification/R7LogTailScalarIntegrableMovingPhase.lean` lines 44–107 (`tendsto_scalarEquation49MovingCutoff_nat`, `aestronglyMeasurable_scalarEquation49MovingCutoff`, `abs_scalarEquation49MovingCutoff_le_one`, `tendsto_setIntegral_scalarEquation49MovingCutoff_nat`). Phase-5 audit verdict (1.1, 1.2, 1.3, 1.4, 1.5): `R7_INDEPENDENT_ADVERSARIAL_AUDIT_20260916.md` — overall verdict `needs-revision`, four of five R7 inputs flagged with a real Lean gap. The 1.1 critical-branch repair is a one-line fix at `R7LogTailCriticalIntegralComparison.lean:104` (`Ioi_subset_Ioi (le_trans zero_le_one hT)` → `Ioi_subset_Ioi hT`); the 1.2–1.4 glue atoms `R7LogTailSectionBridgeAtom.R7_total_variation_escape`, `R7MinSetGeometryAtom.R7_minimum_set_eq_product_univ_zero`, `R7LogLogNormalizerAtom.R7_logLog_normalizer_value` do not yet exist. 1.5 (`R7_CRITICAL_ACTUAL_TAIL_DECAY_EVIDENCE_20260916.md`) is independently clean but its `IntegrableOn` side-condition rides on the broken atom from 1.1. | Repair the `Ioi_subset_Ioi` line, register the three missing glue atoms, register `R7GeneralMatrixSoftCutoffSpectral.lean` into `scripts/NSRTrustedBoundary.lean` (per STATUS_SYNC §"Unregistered real modules" it is in the 65-module gap), replay the trust boundary to refresh the `lake env lean scripts/NSRTrustedBoundary.lean` driver (currently exits 1 with a stale `CoreGapNamespaceProbe` import), and bridge the lean atoms into `manuscript/r2_beta_phase/log_tail_section.tex` body (not only the appendix). |
| 2 | **Readable theorem-page primary-source comparison with explicit hypothesis/conclusion non-subsumption analysis** (Rule 2). | **partial** (Richter), **partial / source_limited** (Hwang), **partial** (Piterbarg-Fatalov). | Phase-3 docs: `R7_HWANG_1980_PRIMARY_THEOREM_COMPARISON_20260916.md` (six-page PDF, SHA-256 `b31a4ce8bbe48cfe628ebbf5e7e41889925b4ebb0bbddf102bed1ded07c61ecf`, printed pp. 1177–1182; verbatim abstract re-recovered via `WebSearch` 2026-09-16; re-fetch blocked because Wayback times out at 135 142 ms and `WebFetch` is blocked for projecteuclid.org/doi.org/zbmath.org/semanticscholar.org/ir.sinica.edu.tw/scispace.com/dml.mathdoc.fr — recorded as `source_limited`). `R7_PITERBARG_FATALOV_PRIMARY_THEOREM_COMPARISON_20260916.md` (Math-Net.Ru English full-text, SHA-256 `01d4b097ecd4428359011e2af469774aea68a88953d336729fe7d3f4c4f8b52a`, 89 pages, printed pp. 1151–1239, Theorems 3.1–3.4 + Lemma 3.1 read; byte-identical to 2026-09-14 recovery). `R7_RICHTER_1985_PRIMARY_THEOREM_COMPARISON_20260916.md` (ZAA 4(3) 1985, SHA-256 `8d455ba7787d5cd0e1f176ba89850d1e2f9a941df1a3f2a92c3b459b98852595`, 11 pp., ems.press `show_pdf` endpoint). All three verdict rows print **non-including at displayed scope** against R7's noncompact fibre + decaying normal coercivity + escape-coordinate TV. Underlying Ellis–Rosen `[167]` and Banach-space auxiliary lemmas remain unexamined (Phase-3 closing note of Piterbarg-Fatalov doc). R7 priority status remains `priority_unverified`. | Either (a) recover the Hwang 1980 publisher PDF on a working channel and re-stamp its theorem-page text, or (b) record an explicit "unexamined routes" list with retirement rule, **and** open the Ellis–Rosen `[167]` primary-text check for the Piterbarg-Fatalov boundary, before any Q2 priority label can be claimed. |
| 3 | **Independent adversarial proof and citation audit** (Rule 3). | **partial** | Phase-5 doc: `R7_INDEPENDENT_ADVERSARIAL_AUDIT_20260916.md` per-input verdicts 1.1 (gap, one-line repair), 1.2 (gap, R7-side glue atom missing), 1.3 (gap, R7 minimum-set Lean atom missing), 1.4 (gap, R7 log-log normalizer atom missing), 1.5 (clean with caveat — rides on 1.1's broken `IntegrableOn`); overall verdict `needs-revision`, priority claim unchanged. Audit coverage snapshot: `todo/NSR_AUDIT_COVERAGE_SNAPSHOT_20260916.json` records `lean_citation_count = 298`, `unique_cited_sources = 297`, `local_import_closure_size = 773`, `missing_cited_files = []`, `uncovered_cited_sources = []` — pure citation-coverage check, not a soundness check. | Audit must be re-run **after** the gap-1 one-line fix lands, **after** the three missing glue atoms are registered, and **after** the trust-boundary driver is repaired (the trusted-boundary replay currently exits 1 — see `R7_REPRODUCIBILITY_MANIFEST_20260916.md` §3.2, and STATUS_SYNC §"Unregistered real modules" — 65 real modules unregistered). |
| 4 | **Reproducible current manuscript build** (Rule 4). | **partial** | Phase-4 doc: `R7_MANUSCRIPT_INTEGRATION_STATUS_20260916.md` — status `partial integration; not submission-ready`. Appendix `manuscript/r2_beta_phase/log_tail_appendix.tex` newly drafted and cross-referenced from `log_tail_main.tex` after the 13th `\input`; not yet `pdflatex`-compiled in this run. Per-input citation matrix shows inputs #2–#10 either still `[TODO: cite …]` or have no Lean module located; inputs #1, #11–#13 have Lean modules on disk but no in-body citation. Phase-5 reproducibility manifest §3.1: `lake build` exits 0 on 9 433 jobs (HEAD `2825f90077feeaa2dc9e02c40b3291dd60ff588a`, dirty tree); §3.2: `lake env lean scripts/NSRTrustedBoundary.lean` **exits 1** with `scripts/NSRTrustedBoundary.lean:710` importing `Research.NoiseSelectedRectification.CoreGapNamespaceProbe` whose source has been removed from the working tree — this is a real reproducibility issue recorded by the manifest itself. Coverage snapshot confirms 0 missing / 0 uncovered Lean citations but explicitly flags itself as a coverage check, not a soundness check. | (a) Repair the `NSRTrustedBoundary.lean:710` stale import (delete or replace with the relocated atoms); (b) re-run `lake env lean scripts/NSRTrustedBoundary.lean` so the trusted-boundary replay is green for the 2026-09-16 commit; (c) compile `manuscript/r2_beta_phase/log_tail_main.tex` twice with the new appendix and verify a clean `log_tail_main.log`; (d) resolve the 9 outstanding `[TODO: cite …]` markers in inputs #3–#10; (e) move the seven-file citation for input #1 from the appendix into the body of `log_tail_section.tex`. |
| 5 | **Dated ranking-provider record for the actual journal, year, and mathematics category** (Rule 5). | **open** | Phase-4 doc §D item 8 (`R7_MANUSCRIPT_INTEGRATION_STATUS_20260916.md`): "Q2 fit evidence. Recover dated provider/category/quartile evidence for any proposed Q2 journal. The current draft contains no such record." The R7 Q2 fit files (`R7_Q2_JOURNAL_FIT_20260914.md`, `R7_Q2_JOURNAL_FIT_PROVIDER_PATH_AUDIT_20260914.md`, `R7_Q2_PROVIDER_2025_FRESH_ACCESS_REPLAY_20260915.md`, `R7_ACTA_APPLICANDAE_2025_RANKING_GATE_RECOVERY_BOUNDARY_20260915.md`, `R7_MEDJM_*` files) are pre-decision scoping only — none closes a dated, named, category-correct Q2 record. `todo.json` explicitly forbids storing any quartile as a project fact. `STATUS_SYNC_20260916.md` final scoreboard: "No manuscript draft in `manuscript/` or `output/` carries a Q2-journal ranking record." | A dated provider/category/quartile record (e.g. Scopus / SJR / JCR 2025) for the specific named target journal in the specific mathematics category, with the URL, retrieval date, and category code on disk, must be added before the achieved label `Q2` may appear. |

### Per-row closure roll-up

- **Closed rows:** 0 / 5.
- **Partial rows:** 4 / 5 (rows 1, 2, 3, 4).
- **Open rows:** 1 / 5 (row 5).
- **Source-limited rows:** Hwang row of gap 2 only (re-fetch blocked
  on 2026-09-16; theorem-page text comes from the 2026-09-14 recovery).
- **Failed rows:** 0 / 5 (no R7 gate has been retired as failed in this
  audit window; `R7_CRITICAL_UNTRUNCATED_MELLIN_NORMALIZER_ROUTE_RETIRED_20260916.md`
  is a route-level retirement, not a gap-level failure).

### Cross-cutting issues surfaced by Phase 5 (not a 6th row)

- **Trust-boundary driver does not replay cleanly** on the 2026-09-16
  checkout (`scripts/NSRTrustedBoundary.lean` exit 1, stale import at
  line 710 of `CoreGapNamespaceProbe`).
- **65 real proof modules are not imported in `NSRTrustedBoundary.lean`**
  (`STATUS_SYNC_20260916.md` §"Unregistered real modules"). The
  audit2 mentions only `R7GeneralMatrixSoftCutoffSpectral.lean`; the
  full list adds 45 `P2NSRS*` modules + 13 others. Without registration
  these cannot be replayed by the gate.
- **Trusted-boundary declaration count is internally inconsistent**
  (`STATUS_SYNC_20260916.md` §"Count discrepancy"): audit1 files record
  `12 225`, audit2 records `11 954`. The proposed `11 947 → 11 954`
  count edits were dropped as based on a wrong premise.
- **`scripts/check_nsr_trusted_boundary.sh` regex precheck was patched
  on 2026-09-16** (strips doc comments before matching) but the
  import-closure stage remains red.

## Verdict

**The R7 lead is not submission-ready for a Q2 journal under the
project's own 14_* / 15_* achieved-label rules.** Zero of the five
achieved-label rows is closed; four are partial, and the fifth (the
dated Q2 ranking-provider record) is open with no on-disk evidence.

Minimum additional steps to reach the `first / high originality / Q2 /
submission_ready` achieved labels, in order:

1. **Fix the critical-branch Lean error** in
   `R7LogTailCriticalIntegralComparison.lean:104`
   (`Ioi_subset_Ioi hT` instead of
   `Ioi_subset_Ioi (le_trans zero_le_one hT)`) and confirm the
   `IntegrableOn` side-condition in
   `R7CriticalTailDecayAtom.criticalActualIntegrand_tail_setIntegral_le_four_div`
   re-proves cleanly.
2. **Write and register the three R7-side glue atoms** flagged in the
   audit (`R7LogTailSectionBridgeAtom.R7_total_variation_escape`,
   `R7MinSetGeometryAtom.R7_minimum_set_eq_product_univ_zero`,
   `R7LogLogNormalizerAtom.R7_logLog_normalizer_value`).
3. **Repair `scripts/NSRTrustedBoundary.lean:710`** so the trusted-
   boundary driver replays exit 0, and register (or move to a
   `_unregistered/` subdir) the 65 proof modules listed in
   `STATUS_SYNC_20260916.md` §"Unregistered real modules"; refresh
   the trusted-boundary declaration count and resolve the
   11 954 / 12 225 discrepancy with a fresh replay.
4. **Close the manuscript integration** per
   `R7_MANUSCRIPT_INTEGRATION_STATUS_20260916.md` §D items 1, 2, 3,
   5, 6, 9: compile the new appendix with the main file, replace the
   nine `[TODO: cite …]` markers, move the seven-file citation for
   `log_tail_section.tex` into the body, add `R7GeneralMatrixSoftCutoffSpectral.lean`
   to the trust boundary, instantiate the registered dominated-
   convergence theorem in `R7LogTailScalarIntegrableRegime`, and
   complete the publisher-format review.
5. **Open (or close) the Hwang re-fetch** when Wayback and WebFetch
   recover; **open the Ellis–Rosen `[167]` check** for the
   Piterbarg-Fatalov boundary; **narrow or retire** each route after
   its finite test.
6. **Add a dated ranking-provider record** (Scopus / SJR / JCR 2025)
   for the specific target Q2 journal in its specific mathematics
   category, with URL + retrieval date + category code on disk.
7. **Re-run the independent adversarial audit** and the
   `R7_REPRODUCIBILITY_MANIFEST` after steps 1–6, and only then permit
   the `first`, `high originality`, `Q2`, or `submission_ready`
   labels to appear — the 14_* / 15_* rules are explicit that these
   are achieved labels and not deadline labels.

Until all seven steps above close, R7 remains
`priority_unverified` per
`14_fastest_q2_submission_operating_constraint_20260915.md` /
`15_one_week_q2_submission_delivery_standard_20260915.md`.