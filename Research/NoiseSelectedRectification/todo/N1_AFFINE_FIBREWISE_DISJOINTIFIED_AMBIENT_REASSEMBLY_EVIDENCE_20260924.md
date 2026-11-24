# N1 affine fibrewise-disjointified ambient reassembly evidence (2026-09-24)

Status: **focused serial replay passed.**

## Artifact

`N1AffineFibrewiseDisjointifiedAmbientReassembly20260924.lean` contains:

- pair-indexed tangent-base disjointification through a reversible natural
  encoding;
- measurable, pairwise-disjoint coordinate and physical cell families;
- exact equality of each physical cell's global coordinate trace with its
  source product cell;
- exact registered raw/frozen COV on each same-index cell;
- monotone restriction of a parent same-index local bound;
- direct instantiation of the registered literal one-time ambient
  reassembly; and
- a parent-cell convenience theorem exposing the remaining producer.

## Focused replay

The integration owner ran:

```sh
lake env lean \
  Research/NoiseSelectedRectification/N1AffineFibrewiseDisjointifiedAmbientReassembly20260924.lean
```

The command passed. Printed declarations depend only on `propext`,
`Classical.choice`, and `Quot.sound`.

## Current evidence classification

The definitions and theorem signatures are kernel-checked evidence of the
intended dependency cut. No parent gate is promoted, and the all-pair uniform
local-bound producer remains open.
