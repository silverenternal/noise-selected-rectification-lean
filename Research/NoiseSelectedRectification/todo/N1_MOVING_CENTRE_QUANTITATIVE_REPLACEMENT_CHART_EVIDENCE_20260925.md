# N1/G2 quantitative replacement-chart evidence (2026-09-25)

## Scope

This is second-stage N1/G2 work.  It does not use or count QTDS, the former
JMAA submission, R4, or R7.

The qualitative strict-IFT constructor independently chooses an
`OpenPartialHomeomorph` at every centre.  Pointwise source openness therefore
does not produce a jointly open moving source graph.  The replacement in
`N1MovingCentreQuantitativeReplacementChart20260925.lean` leaves those chosen
sources behind: it uses the explicit rank-selected product-coordinate formula
and proves injectivity on a ball from a quantitative derivative modulus.

## Kernel-checked results

- `injOn_of_fderiv_close_id`: on a convex set, the bound
  `‖Df - id‖ ≤ 1/2` implies injectivity by the Banach-space mean-value
  inequality.
- `quantitativeReplacementChart`: the globally defined projected-residual and
  orthogonal-kernel coordinate, ambientized by the canonical base derivative
  equivalence.  It is defined without a selected IFT source.
- `quantitativeReplacementChart_eq_localCOVCellChart`: the explicit formula
  agrees pointwise with the old local COV map.  This permits reuse of the
  already checked derivative identities while discarding the old source
  field.
- `exists_quantitativeReplacementOwnedCOVCell`: at every literal stratum
  centre, `C²`, local projected-fibre compatibility, and local stratum
  ownership give a positive ball carrying measurability, quantitative
  injectivity, the actual derivative, determinant lower/oscillation bounds,
  literal stratum slice recognition, and target ownership.  The contract has
  no selected-source-containment clause.
- `exists_reciprocalGridQuantitativeReplacementOwnedCOVCell`: every such ball
  has a smaller reciprocal-grid certificate with radius and determinant lower
  bound both `1/(n+1)`.
- `measurableSet_replacementChart_image_of_subset` and
  `integralOn_replacementChart_image_eq_integralOn_actualDerivative_of_subset`:
  every Borel subcell has a Borel image and satisfies the genuine square
  change-of-variables formula, using replacement injectivity directly.

Focused verification:

```text
lake env lean \
  Research/NoiseSelectedRectification/N1MovingCentreQuantitativeReplacementChart20260925.lean
```

passed.  Printed axioms for the principal declarations are exactly
`propext`, `Classical.choice`, and `Quot.sound`; there is no `sorryAx`.

## Exact remaining moving-centre boundary

This closes pointwise construction and reciprocal-grid COV use for the
replacement chart.  It does not prove that the least valid reciprocal-grid
index is Borel or that the pointwise radii vary continuously.  The current
`HasCleanStratumCompatibility` and `HasLocalStratumOwnership` APIs return
arbitrary neighbourhoods centre by centre; they expose no joint quantitative
modulus.  Consequently a continuous radius on a whole fixed-rank piece still
requires a joint parameterized quantitative IFT hypothesis, or equivalent
continuous lower-bound and derivative-oscillation data on that piece.

No conclusion here says that a replacement ball lies in the independently
chosen strict-IFT source.  Downstream code must consume
`IsQuantitativeReplacementOwnedCOVCell` and its COV theorems rather than
coercing it back to `IsCanonicalOwnedCOVCell`.
