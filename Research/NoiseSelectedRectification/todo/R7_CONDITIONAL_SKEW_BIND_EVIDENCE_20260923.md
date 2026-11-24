# R7 conditional skew-bind transport evidence — 2026-09-23

`R7SkewBindConditionalTransport20260923` establishes the correct
measure-theoretic assembly for an `x`-dependent R7 fibre law. Its source is
`μ.bind (fun x => map (Prod.mk x) (r7LiteralSource ... x))`, rather than a
fixed product measure.  Every literal R7 fibre uses the unconditional finite
weighted normal map theorem, so the module proves the corresponding skew-map
equality with the `r7LiteralTarget` bind family.

The theorem's remaining hypotheses are exactly the two measure-valued kernel
measurability obligations. The installed `measurable_withDensity` API proves
measurability of a parameterized density before restriction, but the source
also restricts by the parameter-dependent set
`(y ↦ a_beta(x)*y/eps) ⁻¹' J`, and the required measurability after applying
`map (Prod.mk x)` has no directly available installed API. This is a genuine
formal bridge obligation, not a posterior conclusion.

Replay: `FlowAArchitectureProofs` passed (9,675 jobs); trusted boundary checked
13,367 declarations; audit coverage 531 cited / 1,025 local / 0 missing /
0 uncovered. Snapshot SHA-256:
`0760a189e3f266c4441a1419f9047da9ee5e7f251a4193d2cb4f0a615acdc9ee`.
