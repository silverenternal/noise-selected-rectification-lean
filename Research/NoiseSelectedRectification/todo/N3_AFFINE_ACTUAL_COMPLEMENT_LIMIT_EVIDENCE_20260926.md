# Actual affine promoted-complement limit (2026-09-26)

The independent full-evidence and countable selected-cell limits both have
coefficient (1) after division by (epsilon). The exact finite-noise
partition theorem for the *same* affine Gaussian prior and residual
likelihood identifies their difference with the literal promoted-region
complement integral. Hence that complement integral is (o(epsilon)).
Dividing its normalized form by the full evidence normalized by (epsilon)
then proves that the actual posterior complement weight tends to zero.

Formal source:
`Research/NoiseSelectedRectification/N3AffineActualComplementLimit20260926.lean`.
The two principal theorems are
`tendsto_affineActualComplementNormalizedMass_zero` and
`tendsto_affineActualComplementPosteriorWeight_zero`. They reuse
`residualEvidence_eq_tsum_promotedAllocatedCells_add_complement` rather than
identifying the selected-cell sum with full evidence at finite noise.

Focused check:

```text
lake env lean Research/NoiseSelectedRectification/N3AffineActualComplementLimit20260926.lean
```

Passed. `#print axioms` reports only `propext`, `Classical.choice`, and
`Quot.sound` for both theorems. This is an exact result for the registered
rank-one affine skeleton; it does not establish corresponding limits for a
general NSR-S model or a manuscript-level novelty claim.
