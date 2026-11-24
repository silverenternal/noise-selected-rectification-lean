# R4 normalized Voronoi half-space mass atom — evidence (2026-09-19)

## Claim

`R4CoalescingVoronoiGaussianNormalizedHalfspaceAtom20260919.lean` proves the
fixed-scale identity

```text
∫_{Iic (l/2)} normalizedWeightedNearestGaussianEnvelope
 + ∫_{Ioi (l/2)} normalizedWeightedNearestGaussianEnvelope = 1
```

when `σ,l,μ>0`, and both selected contact values lie in `[μ,M]`.  The proof
first partitions the whole line into the two measurable Voronoi half-spaces,
uses the literal envelope integrability and positive denominator lower bound,
and then cancels the denominator.  It is a fixed-scale probability split only;
no moving-scale limit, NSR-S identification, or priority claim is made.

## Verification

From repository root:

```text
lake env lean Research/NoiseSelectedRectification/R4CoalescingVoronoiGaussianNormalizedHalfspaceAtom20260919.lean
```

The focused replay succeeds.  `#print axioms` reports only `propext`,
`Classical.choice`, and `Quot.sound`; no `sorryAx` occurs.

Registration points:

- `lakefile.lean`
- `scripts/NSRTrustedBoundary.lean`
- `todo/05_execution_ledger.md`

## Scope boundary

This atom supplies a normalized fixed-scale branch decomposition.  It does not
prove the general NSR-S allocation hypotheses, any coalescing/moving-scale
limit, total-variation convergence, or publication-priority statement.  R4
therefore remains `priority_unverified`.
