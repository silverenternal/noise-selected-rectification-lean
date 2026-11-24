# N6 final gate and phase-order audit R32 (2026-09-13)

This audit rechecks the authoritative execution ledger, final-gate checklist,
and `todo.json` after the latest supporting-atom updates. Only the ten primary
ledger rows determine parent-gate status; supporting atoms and historical
notes cannot promote a gate.

## Phase order and status

The primary order is exactly:

`G0-1, G0-2, G1-1, G1-2, G2-1, G2-2, G2-3, G3-1, G3-2, G4-1`.

Ledger and checklist statuses agree:

| Gate | Ledger | Checklist |
|---|---|---|
| G0-1 | passed | passed |
| G0-2 | passed | passed |
| G1-1 | in_progress | in_progress |
| G1-2 | in_progress | in_progress |
| G2-1 | in_progress | in_progress |
| G2-2 | in_progress | in_progress |
| G2-3 | in_progress | in_progress |
| G3-1 | blocked | blocked |
| G3-2 | blocked | blocked |
| G4-1 | blocked | blocked |

`todo.json` remains consistent with the active plan: N0/N4/N5 are
`completed`, N1/N2 are `in_progress`, and N3/N6 are `pending`. The audit found
159 distinct repository-path references in the ledger and zero missing paths.

## Remaining obligations

The unresolved obligations remain literal comparator/`G_q` translation,
global fibre/coarea and physical-cell budget bridges, posterior
numerator/denominator limits, weak PDE identification, and OU operator
closure. Existing local, witness, conditional, and law-level atoms are not
general NSR-S proofs.

## Reproduction

```text
python -m json.tool todo.json
git diff --check
```

