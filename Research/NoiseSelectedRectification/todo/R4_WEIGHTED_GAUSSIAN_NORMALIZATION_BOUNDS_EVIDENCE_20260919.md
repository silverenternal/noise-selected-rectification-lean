# R4 fixed-scale weighted Gaussian normalization bounds (2026-09-19)

## Scope

`R4BranchAdaptedWeightedGaussianNormalizationBoundsAtom20260919.lean`
composes the independently checked lower-floor and upper-cap mass atoms. Under
`0 < σ`, `0 < μ`, and
`μ ≤ ρ 0, μ ≤ ρ (δ*l), ρ 0 ≤ M, ρ (δ*l) ≤ M`, it proves the literal
normalization constant

```
Z = ∫ y, weightedNearestGaussianEnvelope ρ δ σ l y
```

satisfies

```
μ * sqrt (π / (1 / (2*σ²))) ≤ Z
Z ≤ M * (2 * sqrt (π / (1 / (2*σ²)))) .
```

Thus `Z` is finite and strictly positive at every fixed positive scale. The
module is kernel checked and its public theorem has no `sorryAx`; only the
standard Lean kernel axioms `propext`, `Classical.choice`, and `Quot.sound`
appear in `#print axioms`.

## Verification

```text
lake env lean Research/NoiseSelectedRectification/R4BranchAdaptedWeightedGaussianNormalizationBoundsAtom20260919.lean
```

The result is a fixed-scale denominator sandwich only. It does not establish
moving-scale convergence, posterior identification, total variation, or an
unconditional NSR-S theorem; R4 remains `priority_unverified`.
