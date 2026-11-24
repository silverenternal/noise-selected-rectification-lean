# R7 finite weighted normal-fibre map evidence — 2026-09-23

`R7FiniteWeightedNormalScaleMap20260923.map_weighted_normalScale_eq_target_of_finite`
proves the required fibre-indicator `ENNReal` COV. For `a, eps > 0`, nonnegative
measurable `k`, a measurable target window `J`, and explicit finite weighted
source/target masses, it establishes

```text
map (y ↦ a*y/eps) ((volume.withDensity (ofReal ∘ k)).restrict (T⁻¹ J))
= (volume.withDensity (u ↦ ofReal ((eps/a) * k ((eps/a)*u)))).restrict J.
```

The proof specializes every Borel target set to its indicator, invokes
`integral_comp_normalRescale_mul`, and upgrades through the finite-measure
indicator bridge. Thus it is precisely suitable as a fibre hypothesis for
`R7SkewBindTransport20260923.map_skew_eq_bind`.

It has not yet instantiated `k` as the literal R7 Gaussian-likelihood fibre
or discharged that instance's finite weighted-window masses/measurability in
an `x`-indexed family. No two-dimensional posterior or TV result follows.

Replay: `FlowAArchitectureProofs` passed (9,672 jobs); trusted boundary checked
13,350 declarations and passed; coverage 531 cited / 1,022 local / 0 missing /
0 uncovered. Snapshot SHA-256:
`ef23a5e255acde8b9d864bb841e56ec74cb9fa252e40abba37b63f2945c45f0c`.
