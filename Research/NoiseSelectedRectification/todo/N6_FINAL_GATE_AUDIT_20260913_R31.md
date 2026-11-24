# N6 final gate and phase-order audit R31 (2026-09-13)

## Scope and method

This audit rechecks the authoritative execution ledger, final-gate checklist,
and `todo.json` after the latest G2/G3 supporting atoms. Primary gates are
interpreted only from the ten ledger rows G0-1 through G4-1; resolved proof
subnodes and prose examples do not alter their status. Backtick tokens were
classified as repository paths only when they have a repository path prefix or
an evidence-file extension; mathematical expressions and status strings were
excluded.

## Results

Primary gate order is exactly:

`G0-1, G0-2, G1-1, G1-2, G2-1, G2-2, G2-3, G3-1, G3-2, G4-1`.

All ledger evidence paths classified as files resolve (zero missing paths).
Ledger and checklist statuses agree on every primary gate:

| Gate | Status |
|---|---|
| G0-1 | passed |
| G0-2 | passed |
| G1-1 | in_progress |
| G1-2 | in_progress |
| G2-1 | in_progress |
| G2-2 | in_progress |
| G2-3 | in_progress |
| G3-1 | blocked |
| G3-2 | blocked |
| G4-1 | blocked |

The active-task statuses in `todo.json` remain N0/N4/N5 `completed`, N1/N2
`in_progress`, N3 `pending`, and N6 `pending`. No supporting atom is promoted
to a parent gate. The remaining obligations are unchanged: literal comparator
and `G_q` translation, global normal-tube/coarea and physical-cell budget
bridges, posterior numerator/denominator limits, weak PDE identification, and
OU operator closure.

## Reproduction

```text
python -m json.tool todo.json
git diff --check
```
