# R11 distortion/N2/N6 reference audit (2026-09-13)

The ledger scan initially found 119 path-like references with one stale code
reference, `P2DistortionFactorLimit.lean`; that experiment file is absent.
The ledger now points to the existing discovery evidence document
`todo/G2_DISTORTION_FACTOR_LIMIT_DISCOVERY_EVIDENCE_20260913.md` instead.

After repair, all path-like references resolve and `git diff --check` passes.
The distortion evidence remains `in_progress`, and the N2 blocker/type-audit
and N6 consistency documents remain linked with their existing statuses.
