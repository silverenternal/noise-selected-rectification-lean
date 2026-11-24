# G2-2 affine C1 compact-sandwich same-cross-image evidence — 2026-09-24

Status: passed focused replay.

Artifact:

- `Research/NoiseSelectedRectification/G2_2AffineC1CompactSandwichSameCrossImage20260924.lean`

The theorem uses one half-radius compact-sandwich witness and exports a finite
normal constant together with a bound by the exact weighted `(0,0)` affine
cross-image. It does not use `sliceCharge` and does not claim a global family
or cover.

Focused commands:

```text
lake env lean -o .lake/build/lib/lean/Research/NoiseSelectedRectification/G2_2AffineAlignedGaussianSameCrossImage20260924.olean Research/NoiseSelectedRectification/G2_2AffineAlignedGaussianSameCrossImage20260924.lean
lake env lean Research/NoiseSelectedRectification/G2_2AffineC1CompactSandwichSameCrossImage20260924.lean
```

Result: both exit code `0`. The exported compact-sandwich theorem reports
only `propext`, `Classical.choice`, and `Quot.sound`.
