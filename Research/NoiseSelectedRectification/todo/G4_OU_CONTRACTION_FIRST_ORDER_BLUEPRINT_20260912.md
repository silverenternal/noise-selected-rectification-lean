# G4 OU contraction first-order atom (2026-09-12)

## Scope

This atom isolates the deterministic retained OU scale in the contracted
centre.  It proves the exact rationalized secant formula and its right-hand
zero-refresh limit, then transports that scalar limit to the product-space
contracted centre.

## Formal targets

`OUContractionFirstOrder.lean`:

* `retainedScaleSecant_eq`;
* `retainedScaleSecant_tendsto`;
* `contractedCentreRefreshSecant_eq`;
* `contractedCentreRefreshSecant_tendsto`.

## Boundary

The result concerns a deterministic centre term only.  It does not define or
close the posterior difference-quotient operator, prove dissipation, establish
Sobolev/compression bounds, or imply a global OU/Brenier flow theorem.
