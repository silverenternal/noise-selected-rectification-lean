# R4 compact positive-separation normalized-ratio evidence

Date: 2026-09-24

Focused verification commands:

```sh
lake env lean Research/NoiseSelectedRectification/R4CompactPositiveSeparationUniformRatio20260924.lean
lake build Research.NoiseSelectedRectification.R4CompactPositiveSeparationUniformRatio20260924
lake env lean scripts/NSRTrustedBoundary.lean
bash scripts/check_nsr_trusted_boundary.sh
python3 scripts/NSRAuditCoverage.py --output \
  Research/NoiseSelectedRectification/todo/NSR_AUDIT_COVERAGE_SNAPSHOT_20260924_r4_compact_positive_uniform_ratio.json
git diff --check
```

The module prints only `propext`, `Classical.choice`, and `Quot.sound` for all
four exported declarations.  The registered focused build passed on 2026-09-24, replaying 8,668 jobs.
`lake env lean scripts/NSRTrustedBoundary.lean` checked 14,985 transitive VPSP
declarations.  The whole-tree trust script passed: its source scan found no
`sorry`, custom axiom, or opaque declaration, and its proof-term audit accepted
only standard Lean foundations.  Coverage reported 562 cited Lean sources,
1,239 local import-closure sources, 0 missing, and 0 uncovered; the snapshot is
`NSR_AUDIT_COVERAGE_SNAPSHOT_20260924_r4_compact_positive_uniform_ratio.json`.
`git diff --check` passed.  No unregistered draft or `sorry` source is part of
this atom.
