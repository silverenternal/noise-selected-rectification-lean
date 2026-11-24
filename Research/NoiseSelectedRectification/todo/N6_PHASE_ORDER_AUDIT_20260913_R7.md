# R7 ledger audit (2026-09-13)

The path scan over the execution ledger found 112 path-like references and
one stale wildcard, `todo/G2_FIXED_NORMAL_RECIPROCAL_COMPOSITION_*`.  It was
replaced with the existing evidence file
`todo/G2_FIXED_NORMAL_RECIPROCAL_COMPOSITION_EVIDENCE_20260913.md`.

After repair all 112 references resolve relative to the project root and
`git diff --check` passes.  G2/N2 evidence remains supporting evidence only;
no gate status was changed.
