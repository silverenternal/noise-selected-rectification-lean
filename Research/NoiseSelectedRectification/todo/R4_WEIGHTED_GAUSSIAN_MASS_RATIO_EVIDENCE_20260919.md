# R4 weighted Gaussian mass-ratio atom (2026-09-19)

`R4BranchAdaptedWeightedGaussianMassRatioAtom20260919.lean` proves the
fixed-scale estimate

```text
setIntegral(s, weightedNearestGaussianEnvelope) /
  integral(univ, weightedNearestGaussianEnvelope) ≤ 2 * M / μ
```

for every measurable window `s`, provided `σ>0`, `μ>0`, and both selected
contact values lie in `[μ,M]`.  The proof combines the explicit lower
denominator floor `μ*sqrt(pi/(1/(2σ²)))`, the global cap
`2*M*sqrt(pi/(1/(2σ²)))`, nonnegativity, and positivity of the denominator.
It is a literal fixed-scale ratio bound and makes no moving-scale, posterior,
total-variation, or NSR-S conclusion.

Focused replay:

```text
lake env lean Research/NoiseSelectedRectification/R4BranchAdaptedWeightedGaussianMassRatioAtom20260919.lean
```

passes. `#print axioms` reports only `propext`, `Classical.choice`, and
`Quot.sound`; no `sorryAx` occurs. The module is registered in `lakefile.lean`
and `scripts/NSRTrustedBoundary.lean`. R4 remains `priority_unverified`.
