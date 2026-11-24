# R14 distortion/N2/G3 audit (2026-09-13)

The ledger scan found 123 path-like references and one stale wildcard,
`todo/G2_ENNREAL_RPOW_FACTOR_LIMIT_*`.  It was replaced by the existing
`todo/G2_ENNREAL_RPOW_FACTOR_LIMIT_EVIDENCE_20260913.md`.

After repair all references resolve and `git diff --check` passes.  Distortion
and N2 entries remain `in_progress`; the G3 local-integrability blocker audit
is present and G3-1/G3-2 remain `blocked`.  No gate was promoted.
