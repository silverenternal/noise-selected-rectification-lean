# G1-2 explicit three-channel weighted error evidence (2026-09-19)

## Status

`passed` for the stated measure-level interface; this does not close the
general NSR-S geometry gate.

## Kernel-checked result

`G1_2ThreeChannelWeightedError20260919.lean` proves
`three_channel_weighted_error_eventually_lt`: for three explicit countable
`ENNReal` assemblies with finite total areas and nonnegative real weights, the
common finite-range weighted real truncation error is eventually below every
positive tolerance. It also proves
`three_channel_weighted_error_nonneg`, so the estimate is nonnegative at every
range. The proof intersects the three eventual sets and splits the tolerance
into thirds.

## Verification

```text
lake env lean Research/NoiseSelectedRectification/G1_2ThreeChannelWeightedError20260919.lean
```

The printed axioms contain no `sorryAx`.

## Scope boundary

All three assembly identities, finite-area assumptions, and nonnegative
weights are explicit hypotheses. The result does not establish NSR-S
allocation measurability, ownership, source-to-base image identification, or
the general G1-2/G2-1 geometric bridge; those gates remain `in_progress`.
