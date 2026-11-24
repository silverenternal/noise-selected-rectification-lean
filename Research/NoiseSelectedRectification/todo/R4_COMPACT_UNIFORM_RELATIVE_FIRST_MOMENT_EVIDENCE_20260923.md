# R4 compact uniform relative first moment — evidence (2026-09-23)

`R4BranchAdaptedCompactUniformRelativeFirstMoment20260923.lean` proves a
parameter-uniform, relative first-coordinate moment bound for the *literal*
R4 `weightedNearestGaussianEnvelope`, on its compact rescaled-separation
regime.  Fix `σ > 0`, contact-weight bounds `0 < μ ≤ ρ(0), ρ(δl) ≤ M`, and
`|l| ≤ L`.  The formal theorem supplies the explicit finite constant

```text
B = M (2 I + L G) / (μ G),
I = ∫ |y| gaussianProfile σ y dy,  G = ∫ gaussianProfile σ y dy,
```

and proves `∫ |y| W_l(y) dy ≤ B ∫ W_l(y) dy` simultaneously for every such
`l`.  Its proof derives the translated-Gaussian bound
`∫ |y|gσ(y-l) ≤ I + |l|G`, applies the existing literal two-contact
majorant and positive weighted-envelope mass floor, then divides only by the
proved positive `μG`.

This is an actual compact/moving-separation R4 estimate, rather than a generic
normalization wrapper.  It does **not** establish the noncompact scalar
coalescing kernel estimate for `h_λ(y)=exp(-y^(2m)(y-λ)^(2n)/2)` or the
relative error required for the R4 quotient theorem.

Verification:

```sh
lake env lean Research/NoiseSelectedRectification/R4BranchAdaptedCompactUniformRelativeFirstMoment20260923.lean
```

The module prints axioms for both declarations; the successful replay has no
`sorryAx`.
