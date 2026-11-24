# R7 full/candidate triangle-L1 evidence

**Status:** passed, with a strict scope boundary.

New Lean module `R7FullCandidateTriangleL1Bridge20260924.lean` proves a generic
same-reference density half-L1 triangle inequality under explicit
integrability.  Its R7 specialization imports the actual exact partition from
`R7SelectedRootDensityPartition20260923` and bounds the actual full physical
posterior against an arbitrary integrable third density by the literal omitted
posterior mass plus selected-candidate discrepancy.

It never equates the candidate with the full posterior and does not construct
a uniform density or a uniform-limit theorem.

Verification:

```sh
lake env lean Research/NoiseSelectedRectification/R7FullCandidateTriangleL1Bridge20260924.lean
lake build Research.NoiseSelectedRectification.R7FullCandidateTriangleL1Bridge20260924
```

Both exported declarations report only `propext`, `Classical.choice`, and
`Quot.sound`.

Registered-tree replay completed after registration: `lake build` passed at
9,807 jobs. `lake env lean scripts/NSRTrustedBoundary.lean` checked 14,504
VPSP declarations; `bash scripts/check_nsr_trusted_boundary.sh` passed.
Coverage snapshot
`NSR_AUDIT_COVERAGE_SNAPSHOT_20260924_full_candidate_triangle.json` records
539 cited / 1,157 import closure / 0 missing / 0 uncovered, SHA-256
`9de96dbeeae1939fb5337aa98113a69e9364bc12d906b5c11425cce1e287cc96`.
