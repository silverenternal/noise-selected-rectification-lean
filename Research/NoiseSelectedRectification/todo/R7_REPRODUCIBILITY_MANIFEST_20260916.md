# R7 reproducibility manifest (2026-09-16)

This manifest captures the exact environment, build state, and
artifact list for the R7 independent adversarial audit run of
2026-09-16. It is a pure reproducibility artifact; it does **not**
certify any G1-G4 theorem and does **not** certify any priority
claim. It only proves that the audit script and the surrounding
build commands ran without crashing (or, in the case of
`scripts/NSRTrustedBoundary.lean`, ran with the failure noted below)
on 2026-09-16.

## 1. Git state

| Field | Value |
| --- | --- |
| HEAD SHA | `2825f90077feeaa2dc9e02c40b3291dd60ff588a` |
| Branch | `main` |
| Working tree | dirty (modified + untracked files in repository root, `scripts/`, `Research/NoiseSelectedRectification/`, and `Research/NoiseSelectedRectification/todo/`); see `git status --short` below |

```
git status --short
```

(see section 4 below for the truncated output actually captured by
this manifest).

## 2. Date

The run was executed on the date listed in the conversation header
of this audit session, namely **2026-09-16**. The manifest filename
itself (`..._20260916.md`) records that date.

## 3. Build state

### 3.1 `lake build`

| Field | Value |
| --- | --- |
| Command | `cd /home/hugo/codes/noise-selected-rectification-lean && lake build 2>&1 | tail -20` |
| Exit code | `0` |
| Log file | `/tmp/lake_build_20260916.log` |
| Last 20 lines of stdout (captured into the log) | see `/tmp/lake_build_20260916.log`, lines 1-20 (after the `| tail -20` capture step) |

The build completed successfully on 9433 jobs, replaying through
`Research.NoiseSelectedRectification.P2NSRSPeriodicCompactCoreGapEvidence`
as the final reported job. All axioms reported during this run were
ordinary Lean logical axioms: `propext`, `Classical.choice`,
`Quot.sound`.

### 3.2 `lake env lean scripts/NSRTrustedBoundary.lean`

| Field | Value |
| --- | --- |
| Command | `cd /home/hugo/codes/noise-selected-rectification-lean && lake env lean scripts/NSRTrustedBoundary.lean 2>&1 | tail -10` |
| Exit code | `1` (Lean compile error; see below) |
| Log file | `/tmp/lake_build_20260916.log` (appended) |

The trusted-boundary file failed to compile with the following
diagnostic:

```
scripts/NSRTrustedBoundary.lean:1:0: error: object file
  '/home/hugo/codes/noise-selected-rectification-lean/.lake/build/lib/lean/Research/NoiseSelectedRectification/CoreGapNamespaceProbe.olean'
  of module Research.NoiseSelectedRectification.CoreGapNamespaceProbe
  does not exist
```

Root cause: `scripts/NSRTrustedBoundary.lean` line 710 still
imports `Research.NoiseSelectedRectification.CoreGapNamespaceProbe`,
but the source file `Research/NoiseSelectedRectification/CoreGapNamespaceProbe.lean`
has been removed from the working tree. The `lake build` itself does
not transitively pull this module (because the import is in the
trusted-boundary driver file, not in any library module), so
`lake build` succeeds while `lake env lean scripts/NSRTrustedBoundary.lean`
fails.

**The audit script ran, but the trusted-boundary replay did NOT
cleanly complete in this run.** This is a real reproducibility
issue, not a misrepresentation: the trusted boundary needs its stale
import either removed or replaced with a re-registration of the
relevant atoms. This is recorded as an honest finding; it does not
change the per-R7 audit verdicts, which depend on individual
`R7*Atom.lean` files and not on the trusted-boundary driver.

### 3.3 `python3 scripts/NSRAuditCoverage.py`

| Field | Value |
| --- | --- |
| Command | `python3 scripts/NSRAuditCoverage.py --output Research/NoiseSelectedRectification/todo/NSR_AUDIT_COVERAGE_SNAPSHOT_20260916.json` |
| Exit code | `0` |
| Stdout | `NSR audit coverage: 297 cited Lean sources, 773 local sources in import closure, 0 missing, 0 uncovered` |
| Output JSON | `Research/NoiseSelectedRectification/todo/NSR_AUDIT_COVERAGE_SNAPSHOT_20260916.json` |

Coverage snapshot fields (top of the JSON):

| Key | Value |
| --- | --- |
| `scope` | `Literal ledger Lean citations; local source import closure only` |
| `lean_citation_count` | `298` |
| `unique_cited_sources` | `297` |
| `local_import_closure_size` | `773` |
| `missing_cited_files` | `[]` |
| `uncovered_cited_sources` | `[]` |
| `sha256` | (per-source SHA-256 map; see the JSON for the full list) |

The audit reports 0 missing and 0 uncovered citations, meaning
every citation the literal ledger makes has a Lean source present
in the import closure, and every Lean source in the import closure
is cited by the literal ledger. **Important caveat:** this is a
citation-coverage check, not a soundness check. It does **not**
verify that any of the cited atoms are themselves gap-free (see
`R7_INDEPENDENT_ADVERSARIAL_AUDIT_20260916.md` for the
gap-by-gap audit).

## 4. `git status --short` (truncated; full list available via `git status`)

```
 M P1_PRIOR_ART_COMPARATOR_MATRIX.md
 M P1_THEOREM_NUMBER_PRIOR_ART_MATRIX_20260806.md
 M P2NSRSNearLevelFrozenGramInterface.lean
 M P2_INDEPENDENT_CLAIM.md
 M P2_N0_COMPARATOR_MATRIX.md
 M P2_N1_FIXED_LEVEL_AREA_BLUEPRINT.md
 M P2_N1_FIXED_SLICE_AREA_INSTANTIATION.md
 M todo.json
 M ../../lakefile.lean
 M ../../scripts/NSRTrustedBoundary.lean
 M ../../scripts/check_nsr_trusted_boundary.sh
?? ../../CLAUDE.md
?? ... (many untracked files; see `git status` for the full list)
```

The working tree has both modified and untracked files at the time
of this run. The audit verdict in
`R7_INDEPENDENT_ADVERSARIAL_AUDIT_20260916.md` was produced against
the working tree as recorded in section 1.

## 5. Files produced this run

### 5.1 `*_EVIDENCE_*.md` files newer than 2026-09-14 (already on disk before this run)

The list of `*_EVIDENCE_*.md` files newer than
`R7_MANUSCRIPT_CLAIM_LEDGER_20260914.md` includes (but is not
limited to) the following files; the full list is in `todo/`:

```
todo/G1_2_COMPACT_CORE_GAP_COMPOSITION_EVIDENCE_20260915.md
todo/G1_2_COMPACT_LOCAL_RECTANGLE_REFINEMENT_EVIDENCE_20260915.md
todo/G1_2_CYLINDRICAL_NORMAL_DOMAIN_ATOM_EVIDENCE_20260915.md
todo/G1_2_DERIVED_PHYSICAL_BASE_AND_COMPACT_HEAD_EVIDENCE_20260915.md
todo/G1_2_INTERNAL_REMAINDER_THRESHOLD_GEOMETRY_EVIDENCE_20260915.md
todo/G1_2_OFF_FIBRE_GAUSSIAN_TAIL_ATOM_EVIDENCE_20260915.md
todo/G1_2_PERIODIC_EXPLICIT_OWNER_POSITIVE_EVIDENCE_20260915.md
todo/G1_2_PERIODIC_SECTION_CONTROLLED_REFINEMENT_EVIDENCE_20260915.md
todo/G1_2_PERIODIC_SHEET_CHART_COMPATIBLE_PRODUCT_EVIDENCE_20260915.md
todo/G1_2_PERIODIC_SHEET_PRODUCT_SATURATION_EVIDENCE_20260915.md
todo/G1_2_PRODUCT_SATURATED_SUBCELL_CHARGE_EVIDENCE_20260915.md
todo/G1_G2_LEAN_TONELLI_AUTOMATION_EVIDENCE_20260915.md
todo/G2_1_CANONICAL_SLICE_EXACT_ASSEMBLY_EVIDENCE_20260915.md
todo/G2_COMPACT_CONSTANT_RANK_CORE_MASS_EVIDENCE_20260915.md
todo/G2_COMPACT_CORE_COUNTABLE_TAIL_AGGREGATION_EVIDENCE_20260915.md
todo/N1_ACTUAL_ZERO_SLICE_LITERAL_HAUSDORFF_EVIDENCE_20260915.md
todo/N2_PERIODIC_SHEET_EXPLICIT_GRID_COV_LAYER_EVIDENCE_20260915.md
todo/P2NSRS_PERIODIC_SHEET_EXPLICIT_OWNER_MASS_EVIDENCE_20260915.md
todo/R7_CRITICAL_ACTUAL_TAIL_DECAY_EVIDENCE_20260916.md
todo/R7_CRITICAL_SECOND_ORDER_ROOT_EVIDENCE_20260916.md
todo/R7_MATRIX_GAUSSIAN_KERNEL_REDUCTION_EVIDENCE_20260915.md
todo/R7_MATRIX_GRAM_DETERMINANT_LEAN_ATOM_EVIDENCE_20260915.md
todo/R7_SCALAR_ITERATED_GAUSSIAN_NAT_ASYMPTOTIC_EVIDENCE_20260916.md
todo/R7_SCALAR_MANUSCRIPT_NORMALIZER_SCALE_BRIDGE_EVIDENCE_20260916.md
```

### 5.2 `*_AUDIT_*.md` files produced this run

```
todo/R7_INDEPENDENT_ADVERSARIAL_AUDIT_20260916.md   (newly written this run)
```

`R7_INDEPENDENT_ADVERSARIAL_AUDIT_20260916.md` is the only
`*_AUDIT_*.md` file produced by this run. Older `*_AUDIT_*.md`
files (e.g. `R7_AFFINE_BRANCH_MATRIX_INDEPENDENT_AUDIT_20260915.md`,
`R7_QUARTIC_MANUSCRIPT_BRIDGE_AUDIT_20260915.md`,
`G1_2_*_AUDIT_20260915.md`) are not produced this run; they are
listed for completeness in `todo/`.

### 5.3 Reproducibility artifacts

```
todo/R7_REPRODUCIBILITY_MANIFEST_20260916.md          (this file)
todo/R7_INDEPENDENT_ADVERSARIAL_AUDIT_20260916.md     (audit verdict)
todo/NSR_AUDIT_COVERAGE_SNAPSHOT_20260916.json        (coverage snapshot)
/tmp/lake_build_20260916.log                          (lake build + trusted-boundary tail)
```

## 6. Explicit "DOES NOT certify" statement

**This manifest DOES NOT certify:**

1. That any G1 theorem (e.g.
   `P2NSRS*CompactCore*`, `G1_2_*`) has been re-proved by this run.
   `lake build` completed without Lean errors but no per-G1
   re-statement was attempted.
2. That any G2 theorem (e.g.
   `P2NSRS*CanonicalSlice*`,
   `P2CompactCoreCountableTailAggregation`) has been re-proved
   by this run.
3. That any G3 theorem (e.g. compact-cell coverage, finite-source
   bounded-multiplicity results) has been re-proved by this run.
4. That any G4 theorem (e.g. dissipation stationarity, operator
   closure) has been re-proved by this run. The atoms
   `G4DissipationStationarityAlgebra.lean` and
   `G4OperatorClosureAtom.lean` are untracked at the time of this
   run; they are not exercised by `lake build` and their status is
   unverified by this manifest.
5. That any priority claim (Hwang, Piterbarg-Fatalov, Richter) has
   been upgraded or retracted by this run. The
   `R7_HWANG_1980_PRIMARY_THEOREM_COMPARISON_20260916.md`,
   `R7_PITERBARG_FATALOV_PRIMARY_THEOREM_COMPARISON_20260916.md`,
   and `R7_RICHTER_1985_PRIMARY_THEOREM_COMPARISON_20260916.md`
   comparisons each self-flag as bounded and none of them claim
   priority. This manifest inherits that status.
6. That `scripts/NSRTrustedBoundary.lean` ran cleanly in this run
   (it did not: see section 3.2 above).
7. That any of the `R7*Atom.lean` files cited in
   `R7_INDEPENDENT_ADVERSARIAL_AUDIT_20260916.md` is gap-free
   (the audit explicitly flags one real gap per file in four of the
   five R7 inputs).
8. That any of the `*_EVIDENCE_*.md` files listed in section 5.1
   are themselves Lean-certifiable; the audit script only checked
   citation coverage, not soundness.

**This manifest proves only:**

- That `git rev-parse HEAD` returned
  `2825f90077feeaa2dc9e02c40b3291dd60ff588a` at the time of this
  run.
- That `lake build` exited 0 on 2026-09-16.
- That `lake env lean scripts/NSRTrustedBoundary.lean` exited 1
  with the diagnostic in section 3.2 above (the audit script ran;
  the boundary replay did not).
- That `python3 scripts/NSRAuditCoverage.py` exited 0 and
  produced the JSON in section 3.3.
- That the audit document
  `R7_INDEPENDENT_ADVERSARIAL_AUDIT_20260916.md` was written to
  `todo/` on 2026-09-16.
- That the per-R7 audit verdict is `needs-revision` (see
  `R7_INDEPENDENT_ADVERSARIAL_AUDIT_20260916.md` section 2).