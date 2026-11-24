# R7 zero square-fibre AE boundary

## Exact registered theorems

`R7ScalarPhysicalPosteriorObjects20260923.lean` proves
`scalarPhysicalRawMeasure_zeroXFibre` and
`scalarPhysicalPosteriorMeasure_zeroXFibre`: the literal physical `x=0`
fibre has zero mass under the actual raw and normalized `withDensity` laws.
`R7FiniteProductZeroFibreNullity20260923.lean` proves
`map_squareSignJointMap_restrict_withDensity_volume_prod_zeroXFibre_eq_zero`.
`R7EscapeBranchJacobian20260924.lean` proves
`map_escapeBaseMap_squareSignReference_zero_fibre`.

## Use condition

A future full tagged/escape density argument may discard `t=0` only after it
has identified its own measure and map/restriction with these literal objects.
Nullity of the source fibre is not automatically nullity for an unrelated
reference or pushforward.

## Scope

This clears only the exceptional point for a future a.e. formula. It proves no
pointwise density equality, uniform convergence, total variation, or Scheffé.
