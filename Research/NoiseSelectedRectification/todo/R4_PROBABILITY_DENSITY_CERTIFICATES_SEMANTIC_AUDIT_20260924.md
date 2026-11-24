# R4 probability-density certificates — 03 semantic audit

The source uses exactly the literal display-(14) functions already present in
`R4BranchAdaptedNormalizedL1_20260924.lean`:

- raw kernel: `ρ (δ*y) * h m n L y`;
- selected kernel: `nearestContactWeight ρ δ L y * h m n L y`;
- reference measure: real Lebesgue `volume`;
- selected physical point: `δ * nearestContact L y`;
- contact relation: `τ = δ * L`.

The new manuscript premise `hρnonneg : ∀ x, 0 ≤ ρ x` proves pointwise
nonnegativity of both kernels. Strict positivity of the raw normalizer is not
inferred merely from `ρ 0 > 0`; it is obtained from the verified relative
error bound, positive selected normalizer, and `θ < 1`. Strict positivity of
the selected normalizer is obtained from the verified Hölder half-floor and
positive literal kernel mass.

`LebesgueProbabilityDensityCertificate` records integrability,
pointwise nonnegativity, and integral one. It does not instantiate a setwise
TV definition, prove equality with a supremum over measurable events, define
a pushforward posterior, or assert convergence, priority, or publication
readiness.
