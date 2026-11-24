# R4 weighted Gaussian lower mass atom (2026-09-19)

Status: **kernel-checked fixed-scale denominator lower bound; conditional predecessor.**

`R4BranchAdaptedWeightedGaussianLowerMassAtom20260919.lean` proves that if
`0 < σ`, both selected contact weights are bounded below by `μ > 0`, and the
same values have an explicit finite cap `M`, then

```text
μ * sqrt(pi / (1 / (2*σ^2)))
  ≤ ∫ weightedNearestGaussianEnvelope ρ δ σ l.
```

The proof combines the existing one-contact Gaussian mass lower bound with
pointwise floor domination and the certified integrability/upper cap.  It is
an explicit positive denominator estimate at a fixed scale.  It does not
prove a moving-scale limit, TV estimate, or NSR-S theorem.

Verification from repository root:

```bash
lake env lean Research/NoiseSelectedRectification/R4BranchAdaptedWeightedGaussianLowerMassAtom20260919.lean
```

The focused replay reports only `propext`, `Classical.choice`, and
`Quot.sound`; the module is registered in the Lake roots and trusted-boundary
imports. R4 remains `priority_unverified`.
