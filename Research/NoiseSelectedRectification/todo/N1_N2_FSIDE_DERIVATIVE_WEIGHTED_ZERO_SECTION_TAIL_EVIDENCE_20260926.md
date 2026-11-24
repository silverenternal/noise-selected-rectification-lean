# F-side derivative to same-allocation weighted zero-section tail (2026-09-26)

`N1N2FsideDerivativeWeightedZeroSectionTail20260926.lean` combines the
already proved **generic nonlinear** selected zero-section Hausdorff area
formula and weighted `G_q` charging with a literal F-side hypothesis. If the
actual derivative of `data.forward` obeys `‖DF(z)v‖ ≤ M‖v‖`, `M≥1`, on all
allocated stratum slices, the live normal Gram is bounded by `M^d` there.
The new theorem bounds the countable Gaussian-weighted selected derivative
areas by `M^d` times the intrinsic owner `G_q` sum; if that owner budget is
finite, it produces an arbitrarily small finite-head tail on the **same
canonical allocation**.

The theorem retains explicit `hnonescape`, common tangent dimension, the
global derivative bound, and the intrinsic owner budget. It proves a
zero-fibre weighted area tail. It does not bound the off-fibre finite-noise
likelihood, supply an epsilon-uniform inverse-Jacobian envelope, or prove
canonical nonescape.

Focused command:

```sh
lake env lean Research/NoiseSelectedRectification/N1N2FsideDerivativeWeightedZeroSectionTail20260926.lean
```

Passed. Both exported declarations print only `propext`,
`Classical.choice`, and `Quot.sound`.
