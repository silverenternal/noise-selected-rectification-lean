# G1-2 finite weighted assembly error evidence (2026-09-19)

## Status

`passed` for the stated measure-level interface; this does not close the
general NSR-S geometry gate.

## Kernel-checked result

`G1_2FiniteAreaWeightedAssembly20260919.lean` proves
`finite_weighted_error_eventually_lt`.  For a finite family of indices, each
with an explicit countable `ENNReal` assembly and finite assembled area, and
with nonnegative real weights, the common finite-range weighted error is
eventually smaller than every positive tolerance.  The proof is finite-set
induction, splitting the tolerance between the inserted channel and the
induction remainder and using the previously checked one-channel estimate.
The companion declaration `finite_weighted_error_nonneg` proves the same total
error is nonnegative at every finite range, so the eventual estimate is a
two-sided absolute-error control.

## Verification

```text
lake env lean Research/NoiseSelectedRectification/G1_2FiniteAreaWeightedAssembly20260919.lean
```

The declaration's printed axioms contain no `sorryAx`.

## Scope boundary

The theorem assumes the finite family, per-channel assembly identities,
finite-area hypotheses, and nonnegative weights.  It does not establish
NSR-S ownership, source-to-base image identification, or the G1-2/G2-1
global geometric hypotheses; those gates remain `in_progress`.
