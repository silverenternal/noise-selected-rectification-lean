# N3 finite-head ratio lower bound evidence (2026-09-26)

## Lean artifact

`N3FiniteHeadRatioLowerBound20260926.lean` defines
`VPSP.N3FiniteHeadRatioLowerBound20260926.ratio_ge_of_finite_head_termwise_lower_bound`.

## Statement

Given eventual exact finite-head decompositions of full numerator and denominator,
termwise lower bounds `c * denominator ≤ numerator` on every retained cell and
cemetery, and eventual positivity of the assembled denominator, the assembled
ratio is eventually at least `c`. The proof uses finite-sum monotonicity,
`Finset.mul_sum`, and `le_div_iff₀`.

## Scope

This is pure finite-head analytic middleware. It does not infer physical image
identification, allocation support, cross-cell exclusion, tail domination, or a
generic NSR-S theorem; all such premises remain caller obligations.

## Verification

- `lake build Research.NoiseSelectedRectification.N3FiniteHeadRatioLowerBound20260926`
- trusted-boundary axioms: `propext`, `Classical.choice`, `Quot.sound` only.
