# N3 minimum-rank observable complement evidence (2026-09-25)

`P2NSRSMinimumRankObservableComplement20260925.lean` is kernel-checked.
The theorem
`normalized_test_promotedComplement_tendsto_zero_of_minimumRank_floor`
shows that every bounded scalar observable has normalized numerator tending to
zero on the exact promoted near-level complement.  It combines the
F-derived minimum-rank rescaled evidence floor, the already-proved genuine
posterior complement suppression theorem, and the standard norm estimate for
an integral of a bounded test against a nonnegative likelihood.

The result uses the physical finite-noise denominator
`energyGapEvidence`, so it is not a proxy or quotient-posterior statement.
It does not establish cellwise small-noise limits, a common physical `G_q`
majorant, or the remaining global allocation assembly.

Validation:

```text
lake env lean Research/NoiseSelectedRectification/P2NSRSMinimumRankObservableComplement20260925.lean
```

The declaration depends only on `propext`, `Classical.choice`, and
`Quot.sound`.
