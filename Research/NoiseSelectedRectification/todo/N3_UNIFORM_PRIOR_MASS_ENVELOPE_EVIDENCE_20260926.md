# N3 uniform prior-mass envelope evidence (2026-09-26)

## Lean artifact

`Research/NoiseSelectedRectification/P2N3UniformPriorMassEnvelope20260926.lean`

The file imports `P2NSRSPromotedComplementTail` and proves two caller-facing
bounds for any measurable remainder `R` contained in the promoted near-level
complement, under an arbitrary `[IsProbabilityMeasure μ]`:

- `setIntegral_residualGaussianLikelihood_le_promoted_gap_uniform_prior`
  removes the factor `(μ R).toReal` and bounds the scalar remainder integral by
  `exp (-(choose hnonescape)^2/(2 ε^2))`;
- `norm_setIntegral_test_mul_residualGaussianLikelihood_le_promoted_gap_uniform_prior`
  gives the corresponding bounded-observable numerator bound, with factor
  `bound`.

The proof uses only `μ R ≤ μ univ = 1` and `ENNReal.toReal_mono`; it does not
assume finite-fibre/cardinality, label injectivity, density regularity, or a
physical allocation image theorem.

## Verification

- `lake build Research.NoiseSelectedRectification.P2N3UniformPriorMassEnvelope20260926`
  succeeds (8750 jobs in the current environment).
- The declarations expose only `propext`, `Classical.choice`, and `Quot.sound`
  in `#print axioms`.
- The artifact is registered in `lakefile.lean` and
  `scripts/NSRTrustedBoundary.lean`.

## Scope and remaining obligation

This is an epsilon-uniform *prior-mass* envelope, not a physical-cell theorem.
A caller must still provide measurable remainder, inclusion in the promoted
complement, and any desired identification of that remainder with an allocated
physical off-fibre. The theorem therefore strengthens the N3 off-fibre caller
without closing `N3_FIXED_CELL_PHYSICAL_CALLER` or N6.

The same file additionally proves
`rescaled_setIntegral_residualGaussianLikelihood_tendsto_zero_uniform_prior`:
after division by every finite `epsilon^q`, the scalar remainder integral tends
to zero along positive epsilon. This uses the existing fixed positive-gap
Gaussian asymptotic and the probability-prior unit-mass bound, so it supplies
the epsilon-uniform remainder limits needed by the analytic ratio caller once
physical containment is established.
