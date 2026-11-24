# N3 off-fibre remainder gap envelope (2026-09-26)

## Status

`conditional / implemented middleware`; this is not the generic physical-cell theorem.

## Lean artifact

`Research/NoiseSelectedRectification/P2NSRSPromotedComplementTail.lean`

The new theorem
`VPSP.P2NSRSPromotedComplementTail.setIntegral_residualGaussianLikelihood_le_remainder_gap_mul_measure`
proves that for any measurable remainder `R` satisfying

```text
R ⊆ (nearLevelCanonicalAllocatedRegion ... )ᶜ
```

and any positive noise `epsilon`,

```text
∫ x in R, residualGaussianLikelihood data epsilon x ∂μ
  ≤ exp (-(choose hnonescape)^2 / (2 * epsilon^2)) * (μ R).toReal.
```

The proof uses the literal residual Gaussian likelihood, the promoted F-side
nonescape barrier, `setIntegral_mono_on`, and the actual prior mass of `R`.
No numerator-specific or denominator-specific allocation is introduced.

The companion theorem
`norm_setIntegral_test_mul_residualGaussianLikelihood_le_remainder_gap_mul_measure`
controls a bounded observable numerator by `bound` times the same explicit
remainder envelope.

## What this closes

A physical caller now only needs to provide (i) measurability of its off-fibre
remainder and (ii) containment in the promoted complement, followed by a bound
on `(μ R).toReal`. This is stronger than the previous probability-mass bound,
which discarded the remainder mass and retained only the exponential factor.

## What remains conditional

The current NSR data do not prove that the complement of an arbitrary selected
physical cell is contained in the promoted allocation complement. They also do
not provide a uniform epsilon-dependent bound for the prior mass of each
physical off-fibre remainder. Therefore `N3_FIXED_CELL_PHYSICAL_CALLER` and the
generic physical remainder decomposition remain blocked. This theorem must be
used only after those geometric/measure hypotheses are supplied.

## Verification

```text
lake env lean Research/NoiseSelectedRectification/P2NSRSPromotedComplementTail.lean
```

passes. The theorem uses only the existing trusted boundary (propext,
Classical.choice, Quot.sound); no `sorry` or new axiom is introduced.
