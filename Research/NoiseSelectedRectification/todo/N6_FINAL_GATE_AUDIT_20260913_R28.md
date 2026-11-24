# N6 phase order and registration audit R28 (2026-09-13)

## Scope

Documentation audit of the six Phase 0–5 plans, the execution ledger, the
final-gate checklist and `../todo.json`, using the reproducible literal-file
reference and gate/task checks in `N6_FINAL_GATE_AUDIT_20260913_R27.md`.
This is not a Lean replay or a new theorem certificate.

## Repairs

- The previously reported live normal-Gram continuity atom had no ledger
  entry. Registered its Lean source, blueprint and evidence, retaining its
  explicit equality of derivative kernels to one fixed base kernel. A
  constant-rank assumption alone does not assert that equality.
- The finite-noise centered-source subnode already linked its source and
  evidence. Added the missing blueprint reference to the same subnode so the
  blueprint-first dependency is visible from the authoritative ledger.
- Confirmed that the BL/weak-topology equivalence, conditional posterior
  reassembly and scalar operator semigroup identity each have their
  blueprint/evidence registered. None supplies the missing general geometry,
  uniform cell budget or global weak PDE/OU construction.

## Verified snapshot

The ledger contains 172 literal file-reference occurrences (145 distinct
tokens); Phase 0 contains 3 and the final checklist contains 10. Phases 1–4
contain no literal backtick file tokens under this scan. All 185 occurrences
resolve to files. This includes the ledger's R28 reference; it excludes this
audit's own references and any concurrent work added after the snapshot.

The ten gate rows agree between ledger and checklist, in this exact order:

`G0-1 → G0-2 → G1-1 → G1-2 → G2-1 → G2-2 → G2-3 → G3-1 → G3-2 → G4-1`.

The first two statuses are `passed`, the following five are `in_progress`,
and the final three are `blocked`. Task statuses are unchanged:

| Task | Status | Dependencies |
|---|---|---|
| N0 | completed | none |
| N1 | in_progress | N0 |
| N2 | in_progress | N0, N1 |
| N3 | pending | N1, N2 |
| N4 | completed | N0 |
| N5 | completed | none |
| N6 | pending | N3, N4 |

All declared task proof-map paths resolve. The absent generic physical-cell
`G_q` estimate and general posterior theorem still prevent N6 completion.
No acceptance condition or parent gate is promoted by the registration fixes.
