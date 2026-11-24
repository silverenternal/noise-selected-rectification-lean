# R7 fixed-matrix scalar-rescaling density atom (2026-09-19)

## Registered statement

`R7FixedMatrixScalarRescalingDensity20260919.lean` proves, for every finite
matrix `A`, scalar `r`, precision `s`, and point `x`,

```text
gramEnergy (r • A) x = r^2 * gramEnergy A x
transformedGaussianDensity (r • A) s x
  = transformedGaussianDensity A (s * r^2) x
```

The proof is pointwise and finite: it uses the `mulVec` scalar law and a
finite sum calculation.  No invertibility, integration, moving matrix,
posterior, or asymptotic premise is introduced.

## Verification

Focused command:

```text
lake env lean Research/NoiseSelectedRectification/R7FixedMatrixScalarRescalingDensity20260919.lean
```

passed on 2026-09-19.  The module's `#print axioms` output contains only
`propext`, `Classical.choice`, and `Quot.sound`; it contains no `sorryAx`.

## Scope boundary

This atom records an exact scaling interface for the fixed anisotropic R7
density.  It does not establish the moving-scale NSR-S phase, a normalizer
limit, or a Q2 novelty claim; R7 therefore remains `priority_unverified`.
