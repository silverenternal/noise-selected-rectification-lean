# N2/N3 weighted-tail obstruction (2026-09-26)

Module: `N2N3WeightedTailObstruction20260926.lean`

The theorem `weighted_tail_does_not_force_cemetery_limit` constructs a zero weighted-mass tail certificate (all masses are zero, so every finite-head omitted sum is below every positive threshold) together with a constant cemetery observable equal to `1`. The latter does not tend to `0` along the right-neighbourhood of zero, by Hausdorff uniqueness of limits. Thus an N2 weighted physical-tail estimate, by itself, cannot imply the N3 cemetery/observable limit. An explicit reassembly identity and source-to-physical observable domination remain required. This is a negative obstruction and is not promoted as a generic bridge.

Focused verification:

```text
lake env lean Research/NoiseSelectedRectification/N2N3WeightedTailObstruction20260926.lean
```

No `sorryAx` is used.
