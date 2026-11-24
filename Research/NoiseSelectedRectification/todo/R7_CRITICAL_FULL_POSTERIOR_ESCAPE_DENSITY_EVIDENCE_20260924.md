# R7 critical full-posterior escape density — evidence

`R7CriticalFullPosteriorEscapeDensity20260924.lean` was replayed with:

```text
lake env lean Research/NoiseSelectedRectification/R7CriticalFullPosteriorEscapeDensity20260924.lean
```

The two exported theorems have only the axioms reported by Lean's
`#print axioms` command.  They establish an equality of named measures, not
a conventional total-variation claim.

The active manuscript claim is in
`manuscript/r2_beta_phase/log_tail_section.tex`, lines 38--42.  It requires
the full posterior escape law to approach
`Unif{-1,+1} ⊗ Unif(0,1)`.  The new result reaches the earliest exact common
escape-density representation for that full law, but leaves the analytic
limit of its `D` marginal density entirely open.  Existing critical
escape-density `L¹` convergence is only the `D`--`Q` comparison on the named
weighted positive escape reference, so it cannot justify a full-posterior
uniform or Scheffé conclusion.

## Registration and independent replay

The module is registered in `lakefile.lean` and imported by
`scripts/NSRTrustedBoundary.lean`. The full replay passed on 2026-09-24:

```text
lake build Research.NoiseSelectedRectification.R7CriticalFullPosteriorEscapeDensity20260924
lake env lean scripts/NSRTrustedBoundary.lean
python3 scripts/NSRAuditCoverage.py --output Research/NoiseSelectedRectification/todo/NSR_AUDIT_COVERAGE_SNAPSHOT_20260924_r7_critical_full_posterior_escape.json
git diff --check
```

It completed 8,848 registered build jobs; the boundary scan checked 14,499
VPSP declarations and coverage was 538 cited / 1,155 closure / 0 missing / 0
uncovered. Snapshot SHA-256:
`abc9a9f5ce45501805cea9dd0bfc31a7a70a01eb38b978736392e3a11117d8ed`.
