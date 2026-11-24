# G2-2 affine global product `WithLp` equivalence evidence

`G2_2AffineGlobalProductWithLpEquiv20260924.lean` proves a concrete
`NSRSAmbient 2 ≃L WithLp 2 (R × R)` and the exact `ofLp` equality to
`affineSheetGlobalProductCoordinate`. It then specializes `RawFrozenSeed`:
the frozen-Haar density at that literal global product coordinate equals the
raw affine density. Focused Lean verification passed with only `propext`,
`Classical.choice`, and `Quot.sound`. No selected strict-IFT/canonical-cell
or live-density conclusion is claimed.

Registered replay: `lake build` passed (9,815 jobs); trusted boundary checked
14,546 declarations and its script passed. Coverage: 544 cited / 1,165
closure / 0 missing / 0 uncovered; snapshot SHA-256
`b1172074c79cd6312306f2ff0be9ee1cdeffe028d7be12073589e1b81ee28e3c`.
