# N3 literal posterior finite-head tail, 2026-09-26

Source: `P2N3LiteralPosteriorHeadTail20260926.lean`. Focused check:

```text
lake env lean Research/NoiseSelectedRectification/P2N3LiteralPosteriorHeadTail20260926.lean
exit 0; all four declarations use only propext, Classical.choice, Quot.sound
```

The first theorem decomposes the **actual** `residualPosteriorMeasure` observable on the original promoted finite-head cells plus their literal complement. The second bounds the unit bounded-Lipschitz omitted error by the actual posterior complement mass. The third identifies that mass with the actual Gaussian-likelihood integral over the complement divided by the full evidence. The fourth uses an explicit comparison of each omitted posterior cell mass with `physicalMass n` to prove

```text
posterior(headRegion head)ᶜ ≤ posterior(promotedRegionᶜ)
  + ∑' n : {n // n ∉ head}, physicalMass n.
```

These are exact law-side bridges. The final inequality does **not** derive `physicalMass` from the Route-A `ν/q` image integrals or eliminate the promoted cemetery. Those two quantitative comparisons remain the next producer obligations before `hlaw` in `P2N3RouteAPhysicalTailBLBridge20260926` can be instantiated. The limit-law comparison `hlimit` is also separate.
