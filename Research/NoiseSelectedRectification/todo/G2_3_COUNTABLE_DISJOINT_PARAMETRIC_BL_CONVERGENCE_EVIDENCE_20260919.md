# G2-3 countable-disjoint parametric BL convergence (2026-09-19)

`G2_3CountableDisjointParametricBLConvergence20260919.lean` composes the
countable measurable pairwise-disjoint exhaustion theorem with the
sequence-to-parameter bridge.  For a finite measure `law` with probability
mass, measurable pairwise-disjoint pieces `piece i`, and
`law (⋃ i, piece i) = law univ`, any index
`index : ℝ → ℕ` satisfying
`Tendsto index (𝓝[>] 0) atTop` yields

```text
BoundedLipschitzConverges
  (fun ε => Measure.sum (fun i : Finset.range (index ε) =>
    law.restrict (piece i.1))) law
```

The index, measurability, disjointness, probability, and exhaustion
hypotheses are all explicit.  This is a measure-level composition theorem;
it does not construct an NSR-S index, prove ownership of the pieces, or
identify the abstract restricted sums with an NSR-S posterior head.

## Verification

```text
lake build Research.NoiseSelectedRectification.G2_3CountableDisjointParametricBLConvergence20260919
```

The focused build succeeds.  The module is registered in `lakefile.lean` and
imported by `scripts/NSRTrustedBoundary.lean`; the trusted-boundary audit is
required before treating it as project evidence.
