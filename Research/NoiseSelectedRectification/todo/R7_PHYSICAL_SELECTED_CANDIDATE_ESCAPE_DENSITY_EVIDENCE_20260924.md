# R7 physical selected-candidate escape-density bridge — evidence

**Artifact:** `R7PhysicalSelectedCandidateEscapeDensity20260924.lean`  
**Status:** `passed` as a scoped coordinate-density transport atom.

## Kernel-checked declaration

```lean
escapeProjected_physicalSelectedCandidate_eq_escapeInverseDensity
  (L beta A) (T) (n)
  (hhead : 0 < r7SelectedRootPhysicalRawHeadMass L beta T n)
  (hA : 0 < A)
```

Its conclusion is exactly

```lean
escapeProjected A
  (Measure.map (r7PhysicalToTaggedMap L beta)
    (r7SelectedRootPhysicalCandidateMeasure L beta T n)) =
  (escapePositiveReference.withDensity (escapeSquareLogDensity A)).withDensity
    (escapeInverseDensity A (taggedNormalMarginal (Q L beta T n)))
```

The proof first rewrites with the explicit-positive-head physical candidate
transport `cand L beta T n hhead`, then applies
`escapeProjected_Q_eq_escapeInverseDensity L beta A T n hA`.  Thus the
physical input, selected-head condition, intermediate tagged law, and final
reference are all literal in the checked term.

## Scope audit

The theorem requires both `hhead` and `hA`.  It proves neither their eventual
validity in any asymptotic regime nor a conclusion when either premise is
omitted.  It makes no D–Q comparison and supplies no `L¹`, conventional or
setwise TV, Scheffé, root/cutoff alignment, convergence, priority, or
manuscript claim.

## Verification

From repository root:

```sh
lake env lean Research/NoiseSelectedRectification/R7PhysicalSelectedCandidateEscapeDensity20260924.lean
lake build Research.NoiseSelectedRectification.R7PhysicalSelectedCandidateEscapeDensity20260924
```

Both passed on 2026-09-24; the registered package build completed 8,844
replayed targets. `#print axioms` for the exported declaration reports only
`propext`, `Classical.choice`, and `Quot.sound`.  The module is registered in
`lakefile.lean` and `scripts/NSRTrustedBoundary.lean`.  A fresh complete
trusted-boundary/coverage replay is still the repository-level baseline step
and must be recorded separately.

A fresh post-registration replay checked **14,449** VPSP declarations.
`check_nsr_trusted_boundary.sh` and `git diff --check` passed. Coverage snapshot
`NSR_AUDIT_COVERAGE_SNAPSHOT_20260924_r7_physical_candidate_escape.json`
records 537 cited / 1,144 import-closure / 0 missing / 0 uncovered, SHA-256
`9d839d927711da72f2547a188d0c18e307df93c0f30c3eae27ed30c35dc86ad3`.
