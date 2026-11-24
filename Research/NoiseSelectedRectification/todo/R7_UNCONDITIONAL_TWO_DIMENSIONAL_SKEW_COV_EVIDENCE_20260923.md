# R7 unconditional two-dimensional finite-window skew COV — 2026-09-23

`R7LiteralKernelMeasurability20260923.map_r7Literal_skew_bind_eq_bind_unconditional`
proves the literal R7 finite-window normal-coordinate transport with no
remaining measure-valued-kernel measurability hypotheses.  The source is the
`x`-dependent bind of the restricted Gaussian-likelihood fibres; the map is
`(x,y) ↦ (x, a_beta(x)*y/exp(-L))`; the target is the bind of the exact
rescaled literal fibre measures.

The proof realizes both source and target as `Kernel.withDensity` kernels,
uses an s-finite `compProd + deterministic + swap` tagged-kernel construction
to establish the required measurable families, and combines the certified
fibre `Measure.map` equality with conditional bind transport.

This is a finite-window normal-coordinate COV only. It does not yet compose
with the square/sign branches, identify the full physical posterior target,
or prove total-variation convergence.

Replay: `FlowAArchitectureProofs` passed (9,676 jobs); trusted boundary checked
13,394 declarations; coverage 531 cited / 1,026 local / 0 missing / 0
uncovered. Snapshot SHA-256:
`01e1882207bd41b7635e87efd48aeb8937a527726ca3e52db1da7013e2ada89c`.
