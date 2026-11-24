# Rare isolated-component posterior asymptotics

For the same actual standard Gaussian prior and residual likelihood, let
`ν_ε` be `residualPosteriorMeasure` normalized by the **full** evidence.
Let `U` be the literal union of all isolated boxes in the separate explicit
Plane atlas, and `C_i` its `i`-th fixed isolated cell. Their posterior event
masses are real numbers `ν_ε(U).toReal` and `ν_ε(C_i).toReal`.

First prove the exact finite-noise event identity, for measurable `S` and
`ε>0`: `ν_ε(S).toReal = (∫_S likelihood dμ)/E(ε)`. This ties the claims to
the actual posterior measure, not only a symbolic likelihood ratio.

The isolated aggregate theorem gives `I(ε)/ε²→A>0`; the first-order full
evidence theorem gives `E(ε)/ε→L>0`. Therefore
`ν_ε(U)/ε = (I(ε)/ε²)/(E(ε)/ε) → A/L>0`.
For each fixed `i`, the same argument with its proved cellwise second-order
coefficient `a_i=exp(-((index i)^2+1)/2)/π` gives
`ν_ε(C_i)/ε→a_i/L>0`.

These are one-event rare-component rates. They do not assert a full
second-order posterior law, and the allocation remains the explicit atlas,
not the canonical selected allocation.

## Local status (2026-09-27)

Implemented in `N2PeriodicExplicitRarePosteriorRate20260927.lean` and registered
in the Lake roots and trusted-boundary imports. The exact event identity is
`explicitGaussianPosterior_eventMass_eq_ratio`; the union and fixed-cell rate
theorems are `explicitIsolatedPosteriorMass_div_epsilon_tendsto` and
`explicitIsolatedCellPosteriorMass_div_epsilon_tendsto`. Positivity is recorded
by `explicitIsolatedPosteriorRate_pos` and
`explicitIsolatedCellPosteriorRate_pos`; the union mass vanishes by
`explicitIsolatedPosteriorMass_tendsto_zero`.

The rate denominator is the full Gaussian evidence coefficient. The two rate
theorems' `#print axioms` output contains only `propext`, `Classical.choice`,
and `Quot.sound`.

Validation: `lake build
Research.NoiseSelectedRectification.N2PeriodicExplicitRarePosteriorRate20260927`
passed (8796 jobs). A direct `lake env lean scripts/NSRTrustedBoundary.lean`
check is currently blocked by a missing `.olean` for the separately registered
`N2PeriodicFullCanonicalOwnerIncidenceSplit20260927` module; the full audit
needs a completed build of the concurrently edited registered modules.
