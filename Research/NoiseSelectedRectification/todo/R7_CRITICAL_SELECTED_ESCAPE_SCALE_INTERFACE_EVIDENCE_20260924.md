# R7 critical selected escape-scale interface — evidence

**Artifact:** `R7CriticalSelectedEscapeScaleInterface20260924.lean`  
**Status:** `passed` as a single selected-root-to-physical-escape interface.

## Kernel-checked declaration

`escapeProjected_physicalSelectedCandidate_critical_succ_eq_escapeInverseDensity`
states that, for every supplied nonnegative critical-root sequence and every
`n`, the separately normalized physical candidate at cutoff `n + 1`, mapped
first to the tagged coordinate and then to escape coordinates at
`criticalManuscriptEscapeScale (T (n + 1))`, equals the checked nested
`withDensity` escape representation whose density is `escapeInverseDensity`
of the tagged normal marginal of the literal `Q` candidate.

The proof uses exactly two predecessor facts: positivity of the raw selected
head at the successor cutoff and positivity of the named manuscript scale at
that cutoff.  It then instantiates the existing physical selected-candidate
escape-density theorem.  The zero-cutoff exception remains explicit through
the successor index.

## Scope audit

This is a coordinate-density identity for a supplied selected critical-root
sequence.  It does not establish root existence or selection, compare the
candidate with the full posterior, align the named reference with a
conventional manuscript reference, prove total variation or Scheffé, or
assert any pointwise, uniform, or `L¹` limiting law.

## Verification

From repository root, all commands passed on 2026-09-24:

```sh
lake env lean Research/NoiseSelectedRectification/R7CriticalSelectedEscapeScaleInterface20260924.lean
lake build Research.NoiseSelectedRectification.R7CriticalSelectedEscapeScaleInterface20260924
scripts/check_nsr_trusted_boundary.sh
git diff --check
```

The registered package build completed 8,849 targets.  The declaration's
`#print axioms`, and the complete trusted-boundary replay, report only
`propext`, `Classical.choice`, and `Quot.sound`; the latter checked 14,472
`VPSP` declarations.  The module is registered in `lakefile.lean` and the
trusted-boundary import list.  Coverage is recorded in the companion ledger
entry: 537 cited Lean sources / 1,149 local sources in import closure / 0
missing / 0 uncovered.  Snapshot
`NSR_AUDIT_COVERAGE_SNAPSHOT_20260924_r7_critical_selected_escape_scale_interface.json`,
SHA-256 `843fe757e8c9740686f1e911636ee0d912ea7bddb8e81e1759f444296939fe10`.
