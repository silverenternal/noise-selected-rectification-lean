# R16 scalar/G4/N2 audit (2026-09-13)

The latest ledger scan resolves all 128 path-like references; no stale links
remain.  The scalar lower-bound blocker is recorded by the existing
`todo/G2_SCALAR_TO_AREA_INTERFACE_BLOCKER_20260913.md` interface record (no
separate `scalar lower` file exists).  The G4 boundary-layer axiom audit and
the N2 domination budget audit are present and linked.

`git diff --check` passes.  G2/N2 remain `in_progress`, G4 remains `blocked`,
and no status or theorem was promoted.
