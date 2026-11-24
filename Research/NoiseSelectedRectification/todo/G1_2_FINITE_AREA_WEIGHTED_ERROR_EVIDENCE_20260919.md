# G1-2 finite-area weighted truncation error evidence (2026-09-19)

## Status

`passed` as a kernel-checked measure-level interface; G1-2/G2-1 remain
`in_progress` because the NSR-S ownership, image, and source-to-base hypotheses
are not supplied by this file.

## Checked artifact

`G1_2FiniteAreaWeightedError20260919.lean`

## Claims proved

Given an explicit countable `ENNReal` assembly
`assembledArea = ∑' i, contribution i` with finite assembled area, the file
proves that multiplying the real finite-range truncation error by any fixed
nonnegative weight preserves eventual convergence to zero.  It also proves a
joint two-assembly estimate: two nonnegative weighted errors are eventually
smaller in sum than every positive tolerance (by splitting the tolerance in
half).  The proofs use the previously checked nonnegativity and eventual error
interface and contain no `sorry` or project-specific axioms.

## Verification

```text
lake env lean Research/NoiseSelectedRectification/G1_2FiniteAreaWeightedError20260919.lean
```

The resulting declarations report only the standard Lean logical axioms
`propext`, `Classical.choice`, and `Quot.sound`.

## Scope boundary

This is a weighted measure-level truncation theorem.  It does not identify
actual NSR-S allocated cells, prove geometric ownership, or establish a
general posterior/phase statement.
