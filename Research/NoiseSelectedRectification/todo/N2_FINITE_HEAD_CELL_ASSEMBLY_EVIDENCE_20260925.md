# N2 finite-head cell assembly evidence (2026-09-25)

## Result

`N2FiniteHeadCellAssembly20260925.lean` proves two conditional assembly
lemmas.  Given cellwise limits and a **common** finite head whose full
observable remainder is eventually smaller than `ε/3` and whose target-side
remainder is smaller than `ε/3`, the full observable tends to the target.  The
second theorem accepts a pre-existing finite-head value/limit theorem.  The
proof is the metric triangle inequality plus `tendsto_finset_sum` and uses only
`propext`, `Classical.choice`, and `Quot.sound` transitively.

## Scope boundary

The theorem is analytic middleware.  It does not prove the missing small-noise
cell limits, does not identify a disjointified allocation cell with a chart
image, and does not produce a physical `G_q` majorant or common tail.  Those
premises remain explicit N2/N3 obligations.  It is therefore recorded as a
completed conditional substep while N2 remains `in_progress`.

## Verification

```text
lake env lean Research/NoiseSelectedRectification/N2FiniteHeadCellAssembly20260925.lean
lake env lean scripts/NSRTrustedBoundary.lean
jq empty Research/NoiseSelectedRectification/todo.json
git diff --check
```
