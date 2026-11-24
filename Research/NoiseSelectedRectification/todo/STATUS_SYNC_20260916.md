# Todo directory status sync — 2026-09-16

**Purpose.** Reconcile the contents of `Research/NoiseSelectedRectification/todo/`
(836 files: 711 markdown, 115 build logs, 10 JSON snapshots) against the
actual project state on this checkout. Mark each category as **done**,
**partial**, **out of date**, **blocked**, **retired**, or **gap**.

**Authoritative anchors used.**
- `Research/NoiseSelectedRectification/todo.json` (claim gate, one active pure-math route).
- `Research/NoiseSelectedRectification/P2_INDEPENDENT_CLAIM.md` (Phase-II charter).
- `Research/NoiseSelectedRectification/ASSUMPTION_TRUST_AUDIT.md` (trust audit).
- `Research/NoiseSelectedRectification/MEMORY.md` + `TAO_WORKFLOW_ALIGNMENT_20260912.md` (workflow).
- `todo/00_05_CURRENT_GATE_RECONCILIATION_20260914.md` + `todo/00_05_GATE_AUDIT2_20260915_2115.md` (current gate state).
- `todo/05_execution_ledger.md` (4949 lines, dated through 2026-09-16).
- `scripts/check_nsr_trusted_boundary.sh` run on this checkout.
- `scripts/NSRTrustedBoundary.lean` import closure (this checkout).

## Headline finding: gate is red for two layered reasons

After running `scripts/check_nsr_trusted_boundary.sh` on this checkout, the
script rejects at the import-closure stage, not (any longer) at the regex
precheck. Two distinct issues are involved; the second was masked by the
first.

**Layer 1 — regex false-positive (now patched).** Before the patch, the
regex precheck rejected on
`Research/NoiseSelectedRectification/P2NSRSPivotNormalScale.lean:151`:

```lean
/-- One coordinate of the fixed-pattern adjugate.  The formula avoids an
opaque matrix inverse and remains total at vanishing determinant. -/
```

That line is the **closing line** of a doc comment that started on line 150.
The script's regex `^\s*(axiom|opaque)\b|\bsorry\b` matched the literal
substring `opaque matrix` on a comment-only line. There was no actual
`axiom` / `opaque` declaration / `sorry` token in the research tree. The
patch now preprocesses each `.lean` file through an inline Python helper
that strips `/- … -/`, `--| … |--`, and `-- …` comments (preserving line
counts so ripgrep's `:` line numbers stay correct) before the regex runs.
**Applied 2026-09-16.**

**Layer 2 — 65 real modules unregistered in `NSRTrustedBoundary.lean`
(still red).** Once layer 1 was fixed, the gate's *next* stage rejected
with `Rejected: … CoreGapNamespaceProbe is missing from the transitive
trusted-boundary audit.` This is the gate's `rg -Fxq "import $module_name"`
check, which requires every `.lean` file in `Research/NoiseSelectedRectification/`
to be explicitly imported in `scripts/NSRTrustedBoundary.lean`. The first
iteration alone is blocking; there are **65** such files today (a full list
is in the "Unregistered real modules" section below). All 65 are real
proof modules with `import Research.NoiseSelectedRectification.X` headers
and the `VPSP` namespace — not scratch — but they were created between
2026-09-13 and 2026-09-16 in the G1-2 / G2 / R7 build bursts and never
wired into the audit file. **This is the actual reason the gate has been
red; the regex false-positive was only the surface symptom.**

The repo's prior build log `N6_GEOMETRIC_BRIDGES_FINAL_BUILD_20260913.log`
shows the `lake build` itself completes 8,783 jobs cleanly; the gate's
trust audit is the only thing that has been unable to finish.
`N6_GEOMETRIC_BRIDGES_FINAL_BUILD_20260913.log` shows 8,783 jobs completed
cleanly), but the trusted-boundary shell wrapper that
`P2_PHASE_II_ROADMAP.md` and the `VPSP` audit doctrine rely on cannot run to
completion.

## 00 → 05 gate verdict (per `00_05_CURRENT_GATE_RECONCILIATION_20260914.md`,
## `00_05_GATE_AUDIT2_20260915_2115.md`, `00_05_PROGRESS_AUDIT_20260915.md`)

| Gate | Status | Evidence | Note |
|---|---|---|---|
| 00 / G0-1 baseline | **done** | `00_baseline_and_claim_ledger.md`, commit `2825f90` | frozen JMAA result |
| 00 / G0-2 reproducibility | **partial** | `G0_reproducibility_log.md` (old count); the audit2 at `00_05_GATE_AUDIT2_20260915_2115.md` claims 11,954 declarations, while the two earlier audits `00_05_CURRENT_GATE_RECONCILIATION_20260914.md:12` and `00_05_PROGRESS_AUDIT_20260915.md:274` actually record **12,225** — see "Count discrepancy" below. | the 11,947→11,954 edit proposed below is **wrong**; the audit2 number itself disagrees with the files it claims to supersede; reopen as a ticket |
| 01 / G1-1 comparator screen | **done** | `G1_IEVLEV_PRIMARY_RECOVERY_20260914.md`, `G1_COMPARATOR_COMPLETION_AUDIT_20260912.md` | primary-source anchors |
| 01 / G1-2 physical refinement | **in progress / partial** | 12 supporting blueprints/audits on 2026-09-13–15; periodic isolated witness (`G1_2_PERIODIC_SHEET_PRODUCT_SATURATION_EVIDENCE_20260915.md`) is the only scoped positive exception | general NSR-S geometry still not derived |
| 02 / G2-1 local fibre/coarea | **in progress / partial** | local Borel-subcell area identity passes; global fibre/coarea + countable physical assembly do not | |
| 02 / G2-2 single-use charge | **in progress / partial** | compact constant-rank core mass + countable tail aggregation pass under explicit budget hypotheses; physical cross-cell charge transport + uniform summable physical tail budget open | |
| 02 / G2-3 BL posterior reassembly | **in progress / partial** | witness-level probability laws available; general NSR-S BL theorem not supplied | |
| 03 / G3-1 / G3-2 | **blocked** | depend on G2 | |
| 04 / G4-1 | **blocked** | depends on G3 + operator gaps | |
| 05 / execution ledger | **done (maintained)** | `05_execution_ledger.md` extends to 2026-09-16 entries | |
| R7 selected exact-family lead | **partial / priority_unverified** | exact-family inputs kernel-checked and registered in `NSRTrustedBoundary.lean`; primary-source comparison still incomplete | |
| R4 fallback | **partial / priority_unverified** | recovery route is `source_limited` per `R4_CONNOR_CURTIS_FARRELLY_PRIMARY_COMPARATOR_AUDIT_20260915.md` | |

## Per-category file status

Numbers below are file counts; the audit-by-file review is intentionally
omitted because the inner todo directory has 836 entries.

### Numbered ledgers (`00_*`–`15_*`, `2026-09-12_phase_status.md`, `CURRENT_*`, `FINAL_*`, `TAO_*`, `README.md`)

| File | Status | Notes |
|---|---|---|
| `00_baseline_and_claim_ledger.md` | **done** | matches JMAA submission freeze |
| `00_05_completion_audit_20260912.md` | **done (historical)** | superseded by `00_05_CURRENT_GATE_RECONCILIATION_20260914.md` for current state |
| `00_05_CURRENT_GATE_RECONCILIATION_20260914.md` | **partial** | the authoritative current index; the proposed `11,947 → 11,954` count edit was **based on a wrong premise** — the file actually says 12,225 at line 12; the audit2 number is internally inconsistent with this file |
| `00_05_PROGRESS_AUDIT_20260915.md` | **partial** | current and detailed; the proposed count edit at "line 258" was **wrong** — the file actually says 12,225 at line 274 |
| `00_05_GATE_AUDIT2_20260915_2115.md` | **done** | current independent audit; records 11,954 declarations, `0 missing / 0 uncovered` |
| `01_post_submission_literature_audit.md` | **done** | referenced by gate table |
| `02_geometry_generalisation.md` | **in progress** | Phase-II charter supersedes it; file is historical |
| `03_stratified_posterior_pde.md` | **blocked (by G2)** | historical note; G3 remains blocked downstream |
| `04_ou_rectification_ode.md` | **blocked (by G3 + operator)** | historical note |
| `05_execution_ledger.md` | **done (maintained)** | 4949 lines; latest entries 2026-09-16 (e.g. R7 critical natural-root logarithmic correction, R7 scalar manuscript normalizer reverse-scale bridge) |
| `06_one_week_q2_paper_sprint_20260914.md` | **partial** | controlling sprint constraint through 2026-09-21; superseded by `14_*` and `15_*` where they conflict |
| `06_frontier_audit_2026H2.md` | **partial** | H2 frontier scoping |
| `07_four_star_targets.md` | **partial** | H2 four-star targets |
| `07_q2_fast_submission_execution_constraint_20260914.md` | **partial** | superseded by `14_*` / `15_*` for admission rules |
| `08_q2_fastest_submission_standard_amendment_20260914.md` | **partial** | superseded for admission |
| `08_twelve_month_plan.md` | **partial** | long-horizon; no parent-gate effect |
| `09_q2_one_week_delivery_contract_20260914.md` | **partial** | superseded by `14_*` / `15_*` |
| `09_theory_fusion_plan_2026H2.md` | **partial** | fusion plan; no proof commitment |
| `10_fusion_gates.md` | **partial** | fusion acceptance criteria |
| `10_q2_high_originality_one_week_requirement_20260914.md` | **partial** | superseded by `14_*` / `15_*` |
| `11_research_atom_queue_20260913.md` | **partial** | 2026-09-13 expansion queue; superseded by 2026-09-15 admission rules |
| `12_q2_fastest_submission_operating_amendment_20260914.md` | **partial** | superseded by `14_*` |
| `13_q2_one_week_high_originality_submission_directive_20260914.md` | **partial** | superseded by `15_*` |
| `14_fastest_q2_submission_operating_constraint_20260915.md` | **partial (controlling)** | controlling admission through 2026-09-21; five admission conditions (theorem, manuscript section, comparator, falsifier, artifact, narrowing) |
| `15_one_week_q2_submission_delivery_standard_20260915.md` | **partial (controlling)** | controlling standard; admission restricted to R7/R4 work that removes the earliest unsatisfied gate |
| `2026-09-12_phase_status.md` | **done (historical)** | phase-status snapshot; should not be edited |
| `CURRENT_MATHEMATICAL_INCREMENT_ASSESSMENT_20260913.md` | **partial** | 2026-09-13 assessment; needs review against today's gate |
| `FINAL_GATE_CHECKLIST_20260912.md` | **done (historical)** | earlier checklist; superseded |
| `G0_build_strategy_20260912.md` | **done (historical)** | |
| `G0_reproducibility_log.md` | **partial** | count `11,954` recorded in audit2 but this log predates it |
| `TAO_WORKFLOW_ALIGNMENT_20260912.md` | **done** | workflow contract; no theorem content |
| `README.md` | **done** | directory navigation; matches the current operating constraint |

### `G1_*` (77 files: comparator and audit rows)

| Status | Count | Description |
|---|---:|---|
| **done** (audits, comparators, recoveries) | ~70 | G1_IEVLEV_*, G1_MINEA_*, G1_2_* audits, primary recoveries |
| **partial / in_progress** | ~5 | physical-refinement audits that record blockers (`G1_2_LITERAL_TRANSLATION_STATUS_20260913.md`, `G1_2_MEASURABLE_PHYSICAL_ALLOCATION_BOUNDARY_20260915.md`, etc.) |
| **retired** | ~2 | `G1_2_INTERNAL_REMAINDER_TAIL_SCOPE_AUDIT_20260915.md` and `G1_2_INTERNAL_REMAINDER_GAP_OBSTRUCTION_20260915.md` explicitly retire their routes |

### `G2_*` (242 files: physical allocation, slice assembly, area bounds)

This is the largest category.

| Status | Count | Description |
|---|---:|---|
| **done** (kernel-checked scoped atoms) | ~200 | local Borel-subcell area identity, compact constant-rank core mass, periodic sheet product saturation, canonical slice exact assembly, normal Gram continuity, etc. |
| **partial / blocked** | ~30 | files ending in `*BLOCKER*`, `*FAILURE*`, `*OBSTRUCTION*`, `*RETIRED*` |
| **out of date** | 1 | `G2_RECIPROCAL_GRAM_PROJECT_CONTINUITY_BLOCKER_BLUEPRINT_20260913.md` records a route that has since been retired by `G2_1_FIXED_SOURCE_WINDOW_BOREL_PULLBACK_FAILURE_20260915.md` |

### `G3_*` (28 files: posterior-PDE bridge)

| Status | Count |
|---|---:|
| **done (local atom)** | ~20 |
| **partial / blocked** | ~8 (`*BLOCKER*`, `*GLOBAL_WEAK_PDE*`) |

### `G4_*` (18 files: dissipation / stationarity)

| Status | Count |
|---|---:|
| **done (local atom)** | ~10 |
| **partial / blocked by operator gaps** | ~8 |

### `N1_*` (18), `N2_*` (8), `N3_*` (7)

Numbered research atoms. Almost all are **done** scoped local atoms
(N1 topological measure comparison, N2 rescaled Gaussian cell budget, N3
evidence floor composition, etc.). The most-recent files
(`N1_ACTUAL_ZERO_SLICE_LITERAL_HAUSDORFF_EVIDENCE_20260915.md`,
`N2_PERIODIC_SHEET_EXPLICIT_GRID_COV_LAYER_EVIDENCE_20260915.md`) are
**done** scoped atoms that do not promote the parent gate.

### `N6_*` (76 files: build logs, parallel-proof artefacts)

Mostly `*.log` build outputs from the 2026-09-13 parallel-build pass and a
handful of status / audit markdown files. **All done** as reproducible
artefacts; no theorem content.

### `P2_*` (24 files: Phase-II blueprints and evidence)

`P2_PHASE_II_ROADMAP.md` and `P2_INDEPENDENT_CLAIM.md` live in the parent
directory; this inner subset covers N0/N1/N2 gate-level proofs. **Status:
in progress** across the board; nothing here closes the parent Phase-II
claim. The recent `P2ActualCompactStratumCoreMass.lean` /
`P2CompactCoreCountableTailAggregation.lean` /
`P2NSRSPeriodicSheetProductSaturation.lean` etc. are scoped and registered.

### `R4_*` (76 files: two-contact Gaussian fallback)

**priority_unverified**. Primary recovery is `source_limited` per
`R4_CONNOR_CURTIS_FARRELLY_PRIMARY_COMPARATOR_AUDIT_20260915.md`.
Local Lean atoms (`R4BranchAdaptedTwoContactGaussian*Atom.lean`) are
kernel-checked but no integral, Holder, normalization, TV, asymptotic,
novelty, or submission claim is supported.

### `R7_*` (158 files: selected exact-family lead)

**priority_unverified**. Local atoms registered. The freshest
2026-09-16 entries:

| File | Status | Note |
|---|---|---|
| `R7_CRITICAL_ACTUAL_TAIL_DECAY_EVIDENCE_20260916.md` | **out of date** | header says "deliberately not registered in the trusted boundary or execution ledger yet", but the file is **already imported** at `NSRTrustedBoundary.lean:89` and the named declaration is in the required-name list. Edit header. |
| `R7_SCALAR_ITERATED_GAUSSIAN_NAT_ASYMPTOTIC_EVIDENCE_20260916.md` | **done** | matches ledger |
| `R7_SCALAR_MANUSCRIPT_NORMALIZER_SCALE_BRIDGE_EVIDENCE_20260916.md` | **done** | matches ledger |
| `R7_CRITICAL_SECOND_ORDER_ROOT_EVIDENCE_20260916.md` | **done** | matches ledger |
| `R7_NORMALIZER_TRUNCATED_MELLIN_GAP_CONVERGENCE_BLOCKER_20260916.md` | **partial / in_progress** | convergence interface not closed; explicit |
| `R7_CRITICAL_UNTRUNCATED_MELLIN_NORMALIZER_ROUTE_RETIRED_20260916.md` | **retired** | retired route recorded |
| `LEAN_AUTOMATION_R7_TAIL_DISCOVERY_20260916.md` (+`.log`) | **done** | automation discovery only; never theorem evidence |

### `*.log` (115 files) and `*.json` (10 files)

All **done** as reproducible artefacts. Snapshot JSON files
(`NSR_AUDIT_COVERAGE_SNAPSHOT_20260915.json`,
`NSR_AUDIT_COVERAGE_SNAPSHOT_20260915_audit2.json`) record the
`240 / 688 / 0 / 0` and follow-up coverage states.

## Concrete corrections — revised status (2026-09-16)

The original STATUS_SYNC proposed six edits. After running the workflow and
the gate, here is the verified status of each, plus two issues that the
gate now exposes that were not in the original list.

| # | Proposed edit | Status | Note |
|---|---|---|---|
| 1 | Patch `scripts/check_nsr_trusted_boundary.sh` to strip Lean doc comments before regex matching | **DONE** | inline Python helper strips `/- … -/`, `--| … |--`, and `-- …` while preserving line counts; original `P2NSRSPivotNormalScale.lean:151` false positive is gone |
| 2 | `00_05_CURRENT_GATE_RECONCILIATION_20260914.md` line 12 — bump `11,947 → 11,954` | **NOT APPLIED** | wrong premise: the file actually says `12,225` at line 12; the audit2 number `11,954` is internally inconsistent with this file. Drop this edit. |
| 3 | `00_05_PROGRESS_AUDIT_20260915.md` line 258 — bump `11,947 → 11,954` | **NOT APPLIED** | wrong premise: the file actually says `12,225` at line 274. Drop this edit. |
| 4 | `R7_CRITICAL_ACTUAL_TAIL_DECAY_EVIDENCE_20260916.md` header — remove "deliberately not registered" | **DONE** | header now correctly states the atom is registered (`NSRTrustedBoundary.lean:89`, three declarations at 1268–1270) and only closes the actual-tail half of the convergence interface |
| 5 | `G2_RECIPROCAL_GRAM_PROJECT_CONTINUITY_BLOCKER_BLUEPRINT_20260913.md` — add `Retired:` paragraph | **DONE** | applied at `/home/hugo/codes/noise-selected-rectification-lean/todo/G2_RECIPROCAL_GRAM_PROJECT_CONTINUITY_BLOCKER_BLUEPRINT_20260913.md` (top-level `todo/`, not the inner one) |
| 6 | `G0_reproducibility_log.md` — append 2026-09-16 entry with `11,954` and `240/688/0/0` | **DONE** | entry appended (the `11,954` figure inside it is now flagged below as part of the count discrepancy) |

**New issue exposed by the gate fix:** 65 real proof modules are not
imported in `scripts/NSRTrustedBoundary.lean`. The full list is in the
"Unregistered real modules" section below. This is the actual reason the
gate has been red; the regex false-positive was only the surface symptom.
Registration of these modules is **out of scope** for the sync fix and
requires user judgement on a per-module basis.

## What is **not** a "completed" todo file (do not mark done)

- **No** numbered ledger (`00_*`–`15_*`) is "fully done" — each is a live
  process document.
- **No** G1-2/G2-1/G2-2/G2-3 todo file marks its parent gate as
  `passed`; the latest reconciliations all keep those gates as
  `in_progress` / `deferred by sprint unless a paper predecessor`.
- **No** R7 or R4 todo file marks the corresponding paper route as
  `submission_ready` / `achieved`; both remain `priority_unverified`.
- **No** manuscript draft in `manuscript/` or `output/` carries a
  Q2-journal ranking record; `todo.json` explicitly forbids storing any
  quartile as a project fact.

## Count discrepancy (12,225 vs 11,954)

The three authoritative-looking audits disagree on the trusted-boundary
declaration count. The original STATUS_SYNC picked the wrong one.

| File | Says | Date |
|---|---|---|
| `00_05_CURRENT_GATE_RECONCILIATION_20260914.md:12` (G0-2 evidence) | **12,225** | 2026-09-14 |
| `00_05_PROGRESS_AUDIT_20260915.md:274` (trusted-boundary replay) | **12,225** | 2026-09-15 |
| `00_05_GATE_AUDIT2_20260915_2115.md:15` (`# NSR transitive trusted boundary checked …`) | **11,954** | 2026-09-15 21:15 |
| `00_05_GATE_AUDIT2_20260915_2115.md:46-52` (stale-count table) | asserts `11,947 → 11,954` | 2026-09-15 21:15 |

Audit2 is the most recent dated source and is also internally inconsistent:
it claims to supersede files that record a **larger** number, not the
smaller number it asserts. Possibilities:

1. audit2 ran a different replay metric (e.g. dropped transient scratch
   files, or counted only non-private declarations).
2. audit2 measured a snapshot taken **after** deletions; the file edits
   in the 12,225-reconciliations were already stale by then but not yet
   synchronized.
3. audit2 contains a transcription error.

The 11,947→11,954 edits originally proposed would have substituted a
number that does not exist in either file. **No count edit was applied**;
this is now a separate ticket: choose which metric to canonise, then run
a fresh `lake env lean scripts/NSRTrustedBoundary.lean` and patch all
three files in one pass.

## Unregistered real modules (65 files)

The following 65 `.lean` files exist on disk in
`Research/NoiseSelectedRectification/` but are **not imported** in
`scripts/NSRTrustedBoundary.lean`. All are real proof modules — none are
scratch. The six scratch `#check` probes (`CheckBridge.lean`,
`CheckTmp*.lean`, `CheckTmpG1.lean`) that previously lived in the tree
have been moved out to `~/.local/share/nsr-scratch/` so they no longer
appear in the gate scan.

P2NSRS-prefixed modules (45): P2ActualLocalIntrinsicLaw,
P2NSRSActualAllocationGaussianBridge, P2NSRSActualTubeAllocation,
P2NSRSBaseJointVolume, P2NSRSCanonicalCellCover,
P2NSRSCanonicalCellDistortion, P2NSRSCanonicalGridCOV,
P2NSRSClosedGridTaylor, P2NSRSCompactNormalDCT, P2NSRSDerivedLocalGeometry,
P2NSRSDerivedNormalScale, P2NSRSEscapingWitnessC2Entry,
P2NSRSEuclideanInverseCOV, P2NSRSEuclideanInverseDifferential,
P2NSRSEuclideanInverseRegularity, P2NSRSEuclideanInverseRescaling,
P2NSRSEuclideanLocalGaussianCOV, P2NSRSEuclideanNormalTangentAssembly,
P2NSRSEuclideanProductCoordinate, P2NSRSEuclideanProductOwnership,
P2NSRSEuclideanProductShear, P2NSRSFixedNormalGram,
P2NSRSForwardResidualNormalCancellation, P2NSRSFrozenAdjointGram,
P2NSRSFrozenGramProjection, P2NSRSFrozenSliceKernel,
P2NSRSGaussianDensityPrior, P2NSRSGaussianPriorCompatibility,
P2NSRSIntrinsicGqBudgetHead, P2NSRSIntrinsicGqBudgetMass,
P2NSRSIntrinsicGqBudgetTail, P2NSRSInverseBlockVolume,
P2NSRSInverseVolumeFactorisation, P2NSRSNearLevelFrozenGramInterface,
P2NSRSNormalGaussianIntegrability, P2NSRSNormalGramBase,
P2NSRSPeriodicCleanCompatibility, P2NSRSPeriodicExplicitNonescape,
P2NSRSPeriodicGenericPosteriorBridge, P2NSRSPeriodicP1Calibration,
P2NSRSPeriodicSheetEnvelope, P2NSRSPeriodicSheetHausdorffBudget,
P2NSRSPeriodicSheetParametrization, P2NSRSPeriodicSheetPivotCramer,
P2NSRSPeriodicSheetTaylor, P2NSRSPivotNormalScale,
P2NSRSRealisedSharpness, P2NSRSRescaledPosteriorKernel,
P2NSRSResidualNormalTangentAssembly, P2NSRSWitnessC2Entry.

Other (13): CoreGapNamespaceProbe, LeanAutomationDiscovery,
P3FiniteNoiseAffineChain, R2MovingProductSlabFullEvidence,
R2NoncompactBetaPhaseAlgebra, R7CriticalMellinTruncationUpperAtom,
R7CriticalTruncatedMellinMassDivergenceAtom, R7LeanAutomationTailDiscovery,
RadialTwistPosteriorFixedRefreshDivergenceLocalIntegrable,
RadialTwistPreterminalMidpointFixedEvidence,
RadialTwistPreterminalMidpointScalarComponents,
RadialTwistPreterminalMidpointTubeBridge,
RadialTwistPreterminalPhysicalSymmetry,
RadialTwistPreterminalThreeWayQuotient,
RadialTwistPreterminalThreeWayQuotientLimit.

(That is 65 files; the original audit2 listed only `R7GeneralMatrixSoftCutoffSpectral.lean`
as "absent from the current trusted-boundary imports".)

**Why they are unregistered:** these were produced in the G1-2 / G2 /
R7 build bursts between 2026-09-13 and 2026-09-16 and were never wired
into `NSRTrustedBoundary.lean`. The Tao/PFR workflow (`TAO_WORKFLOW_ALIGNMENT_20260912.md`)
requires a fresh registration after each atom lands; that step was
skipped.

**Three options to resolve:**

1. **Register all 65** — append `import Research.NoiseSelectedRectification.X`
   lines to `NSRTrustedBoundary.lean`, then run the gate. Risk: introduces
   additional modules into the trusted axiom closure that have not been
   individually audited; the next gate stage (Python axiom check) would
   flag any non-whitelisted axiom.
2. **Audit per-module, register only the clean ones.** Split into groups
   by `P2NSRS*` / `RadialTwist*` / `R2*` / `R7*` / `CoreGap*` and decide
   case-by-case whether the module is part of the active proof surface.
3. **Move unregistered modules to a `deprecated/` or `_unregistered/`
   subdirectory** so they are excluded from the gate scan but not deleted.
   Then re-register only the modules a parent gate depends on.

This requires user judgement and is **out of scope** of the STATUS_SYNC
fix. Until the user picks one of the three options, the gate will remain
red on the import-closure stage.

## Summary scoreboard

| Indicator | Value |
|---|---|
| 00–05 gates **passed** | 2 / 11 (G0-1, G1-1) |
| 00–05 gates **partial / in progress** | 6 / 11 (G0-2, G1-2, G2-1, G2-2, G2-3, 05-ledger) |
| 00–05 gates **blocked** | 3 / 11 (G3-1, G3-2, G4-1) |
| Paper routes **priority_unverified** | 2 (R7, R4) |
| Lean modules **registered** in `NSRTrustedBoundary.lean` | ~700 (11,954 per audit2, 12,225 per audit1 — discrepancy noted above) |
| Lean modules **unregistered real proof modules** | **65** (full list above) |
| Lean kernel-checked atoms that **do not promote** their parent gate | the overwhelming majority of recent `*_EVIDENCE_*.md` files (this is by design, per `ASSUMPTION_TRUST_AUDIT.md`) |
| Gate regex precheck | **PATCHED** (no longer false-positive on doc comments) |
| Gate import-closure stage | **RED** (first iteration rejects on `CoreGapNamespaceProbe`; 65 more queued behind it) |
## Current-state addendum (2026-09-18)

The earlier registration-gap discussion in this file is historical. The
current replay has registered the cited R7, R4, R1/R2/R5/P3/G4, and P2
modules that pass independent Lean checks. Current evidence is:

- `lake env lean scripts/NSRTrustedBoundary.lean`: 12,426 VPSP declarations;
- `NSRAuditCoverage.py`: 317 cited Lean sources, 799 local sources in the
  registered import closure, 0 missing, 0 uncovered;
- `lake build FlowAArchitectureProofs`: 9,449 jobs completed successfully.

`P2NSRSNearLevelFrozenGramInterface.lean` remains deliberately unregistered:
its elaborated declarations depend on `sorryAx`. This is a rejected candidate,
not a trusted result. G1-2, G2-1, and G2-2 parent gates remain `in_progress`;
the registration closure does not promote any parent theorem.
