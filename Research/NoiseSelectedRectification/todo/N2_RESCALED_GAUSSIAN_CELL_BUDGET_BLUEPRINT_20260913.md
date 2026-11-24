# N2 rescaled Gaussian cell budget blueprint (2026-09-13)

## Claim
Under a literal measurable radius localization `cell ⊆ {rho ≤ c ε}`, nonnegative base density `g0`, and the a.e. intrinsic comparison `g0 ≤ rho^q * Gq`, prove
`∫_cell g0 ≤ (c ε)^q * ∫ Gq` uniformly in `ε` in the stated range.

## Scope
This is a conditional measure-theoretic bridge. It does not construct `rho`, prove physical-cell containment, or identify `Gq` with NSR-S geometry. Those remain G2/N2 obligations.

## Kernel checks
Use `P1SmallRadiusIncidenceBudget.integralOn_smallRadiusSet_le_budget`; derive cell bound by monotonicity after proving `cell ⊆ smallRadiusSet`.
