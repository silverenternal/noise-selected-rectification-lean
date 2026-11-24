# Second-stage evidence-path audit (2026-09-26)

## Scope

This audit covers the active second-stage tasks N1, N2, N3, and the pending N6 source gate. QTDS, the rejected original JMAA submission, R4, and R7 are excluded by the `todo.json` active-scope rule. The audit checks that every path cited by an active task's `evidence` or `blocked_interfaces` is present, and that the three latest atoms have direct evidence entries.

## Results

- N1: 202 completed substeps; 3 blocked/interface references. All cited evidence paths exist. Direct entries now include `N1_AFFINE_CORE_RELATIVE_BALL_MIDDLEWARE_EVIDENCE_20260926.md`, `N1_AFFINE_CORE_RELATIVE_BALL_MONOTONICITY_EVIDENCE_20260926.md`, and `N1_AFFINE_CORE_CHILD_SUBSET_EVIDENCE_20260926.md`.
- N2: 131 completed substeps; 6 blocked/interface references. All cited evidence paths exist. Direct entries now include the repeated-label G_q bridge, countable owner budget, physical Spec adapter, affine compact-cell caller, and weighted-tail budget evidence files. Duplicate fixed-slice evidence entries were removed from the task-level list; no theorem status was changed.
- N3: 47 completed substeps; 2 blocked/interface references. All cited evidence paths exist, including the whole-region/single-cell evidence-floor obstruction and the shared-majorant budget evidence.
- N6: pending; 1 blocked interface. All three source-gate audit files and every transitive path cited by the blocked interface exist. The final theorem composition remains blocked because the N3 physical cell image/gap and same-allocation posterior assembly gates are not closed.

The task-level evidence lists are path-complete after normalizing prose references and removing one duplicate. This is a path audit only: it does not promote any caller, obstruction, or conditional middleware to a generic NSR-S theorem, and it does not alter N1/N2/N3/N6 statuses.

## Reproduction

From `Research/NoiseSelectedRectification`:

```bash
jq empty todo.json
python3 scripts/NSRAuditCoverage.py
lake env lean scripts/NSRTrustedBoundary.lean
```

The recursive path check used `todo.json` as the source of truth and verified each `todo/*.md` path under this directory. The latest full verification remains recorded in `todo/SECOND_STAGE_CURRENT_REPLAY_AUDIT_20260926.md` and `todo/05_execution_ledger.md`.

## Final interval-adapter path replay (2026-09-26)

Re-running the recursive active-task path check after the N3 interval adapter
registration found 120 distinct cited paths and zero missing paths. Current
active-task counts are N1 207 completed substeps, N2 135, N3 54, and N6
pending. This remains a path-integrity audit only; the three N2 physical
interfaces and N3/N6 assembly gates remain unresolved.

The weighted finite-head evidence path is present after registration; the
recursive active-task path audit still reports zero missing paths.

## Registered-producer coverage reconciliation (2026-09-26)

Five registered 2026-09-26 modules that were previously present in the Lean
import graph but under-described in the task lists are now explicitly recorded:
local Euclidean joint-Jacobian cancellation, safe-core atlas obstruction,
affine promoted-cell image identification, normal-to-physical Spec caller
consequences, and the physical remainder ratio caller. Recursive path replay
now finds 124 distinct cited paths and zero missing paths.

After registering the density-transfer evidence and repaired N3 obstruction,
the recursive path audit finds 126 cited paths and zero missing paths.

The N2 density/majorant evidence path is present; the recursive path audit now
finds 127 cited paths and zero missing paths.

The density-tail consumer evidence is registered; recursive path count is now
128 with zero missing paths.

The parameter-dependent density evidence path is present; recursive audit now
finds 129 cited paths and zero missing paths.

The N3 observable-tail evidence path is present; recursive audit now finds 130
cited paths and zero missing paths.

The blocked-interface schema audit found and normalized one bare N1 string into
an explicit blocked record; all recursive evidence paths remain present.

The blocked-interface schema replay found zero malformed entries across N1,
N2, N3, and N6; every entry has an explicit status and next action.

Active registration closure replay found no unlisted N1/N2/N3/P2N module; the
only excluded 2026-09-26 candidate remains explicitly retired.

Recursive status scan confirms that N6 is the only pending node; no pending or
failed child task is left without an explicit phase disposition.

`python3 scripts/NSRSecondStageAudit.py` now reproduces the scope/status/schema
check: 70 task-level evidence references, missing 0, malformed blocked
interfaces 0, pending child tasks 0.

The reproducible audit script now covers the full recursive `todo.json` path
set: 70 task-level references and 134 recursive references, all present.
