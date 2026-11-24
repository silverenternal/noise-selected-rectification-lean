# N1/G2 canonical/frozen Gram and pure-dimensional caller evidence

## Scope

This record belongs only to the active second-stage N1/G2 programme. QTDS,
the original JMAA manuscript and its transfer package, R4, and R7 are
preceding-stage archives and contribute zero to this gate.

## Kernel-checked declarations

`N1CanonicalForwardFrozenRelativeGram20260925.lean` proves, under literal
same-stratum normal-rank equality and the existing strengthened derivative
ball, the moving forward normal Gram comparison

```text
normalGram z ≤ 3 ^ normalRank z *
  normalGramFactor (canonicalNormalRestriction
    (fderiv (derivativeRangeResidual forward x) z)).
```

The proof transfers the half-Cramer lower bound from the fixed base normal
space to the moving canonical normal space and uses the relative Gram lemma.
Its constant is rank-only and contains no centre operator norm or Cramer
scale denominator.

`N1PureDimensionalEnergySafeCaller20260925.lean` composes this comparison
with the energy-safe relative multiplier bound and the exact zero-slice
principal-charge identity. It proves the literal pointwise integrand estimate
with coefficient

```text
5 ^ finrank (NSRSAmbient d) * exp 2 * 3 ^ normalRank x.
```

The coefficient is independent of the centre derivative norm and of the
local Cramer scale. Same-stratum rank equality is supplied by
`HasZeroFibreStratumDimensions` and exact owner membership.

## Verification

```text
lake build Research.NoiseSelectedRectification.N1CanonicalForwardFrozenRelativeGram20260925 \
  Research.NoiseSelectedRectification.N1PureDimensionalEnergySafeCaller20260925
```

Passed on 2026-09-25. The final pure-dimensional declaration prints only
`propext`, `Classical.choice`, and `Quot.sound`; `rg` finds no `sorry` or
`admit` in either module. Both modules are registered in `lakefile.lean` and
`scripts/NSRTrustedBoundary.lean`.

## Remaining boundary

This closes the local M-free pointwise caller. The old
`integratedFiniteNoiseFactor` still contains sigma powers because it belongs
to the earlier envelope route; those powers are not a remaining obligation
for this pure-dimensional route. The actual remaining work is a direct
normal/tangent integration theorem for the pure-dimensional bound, followed
by the rankwise same-allocation producer and global finite-noise `tsum`.
The sigma/q weighted-factor route remains recorded as a conditional backup,
not as a prerequisite for the new pointwise route.

`N1PureDimensionalGaussianIntegration20260925.lean` now closes the generic
measure-theoretic middleware: an ENNReal pointwise bound by
`A * exp(-‖u‖²/2)`, together with the Gaussian mass identity, yields the
exact factor `A * (2*pi)^(finrank/2)`. Since this is an upper bound on a
lintegral, no separate measurability premise is needed beyond the pointwise
ENNReal inequality. The theorem is independent of the old sigma-envelope.
The remaining work is to instantiate its `f` and `A` with the literal NSR
normal section and then perform tangent-cell integration.

The same module now also instantiates this middleware on the literal NSR
normal section. Under exact owner-stratum dimension compatibility, the
normal-coordinate lintegral is bounded by the pure-dimensional coefficient
times the literal principal charge and Gaussian mass. The declaration is
kernel-checked and leaves only outer tangent-cell integration and allocation
reassembly.

`N1PureDimensionalTangentIntegration20260925.lean` adds the outer ENNReal
constant-factor tangent integration middleware. Given the pointwise normal
section estimate on a restricted tangent cell, it proves the cell integral is
bounded by the same finite constant times the restricted principal charge.
The remaining caller obligation is to supply the literal normal-section
bound on every tangent point of the allocated cell.

The same module now proves `ae_restrict_bound_of_ae_on_cell`: when the
allocation supplies `MeasurableSet cell`, an ambient Hausdorff-measure AE
bound with the explicit implication `t ∈ cell → P t` transfers exactly to
`Measure.restrict cell` via `ae_restrict_iff'`.

`N1PureDimensionalFiniteNoiseProducer20260925.lean` names the literal inner
normal mass and principal charge and proves the exact definitional expansion
of `finiteNoiseCellMass`. Its conditional producer theorem now consumes a
restricted-measure normal bound and returns the corresponding finite-noise
cell bound with the same constant. No uniform or global premise is hidden.

The producer namespace also exports `literalRestrictedBound_of_ambientBound`,
which turns the ambient literal AE estimate into the exact restricted-cell
premise via `ae_restrict_iff'`. The only unfilled input is the ambient pure
normal bound itself.

`literalRestrictedBound_of_pointwiseCellBound` further packages the common
case used by the pure normal theorem: a pointwise estimate on every tangent
point of a measurable cell automatically yields the restricted-measure AE
premise.
