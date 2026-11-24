# Actual finite canonical head rank suppression

`P2NSRSFiniteHeadRankSuppression.lean` proves three statements for a literal
`Finset` of indices of the unchanged canonical physical allocation:

1. `integral_headRegion_eq_sum`: the actual Gaussian-prior likelihood mass
   on the physical finite head union equals the sum of the actual cell
   masses. Measurability and disjointness come from the existing allocation.
   Integrability is obtained from the containing closed source balls and
   actual Gaussian-density conversion, before using finite additivity.
2. `exists_headRegion_mass_le_noise_pow`: if each selected canonical base
   rank is at least q, derive a finite nonnegative K for the whole fixed
   head such that its mass is at most `K * epsilon^q` whenever
   `0 < epsilon ≤ 1`. K is the finite sum of the per-cell constants already
   derived by `P2NSRSCanonicalSourceRankBound`. There is no new free budget,
   infinite summability premise, or local mass bound hypothesis.
3. `tendsto_headRegion_mass_div_noise_pow_zero`: if all selected base ranks
   are strictly greater than q, use the preceding estimate at q+1 and
   squeeze actual head mass divided by `epsilon^q` between zero and
   `K * epsilon`. The result is convergence to zero through positive noise.
   Empty heads are included without a separate assumption.

Focused command from repository root:

```text
lake env lean Research/NoiseSelectedRectification/P2NSRSFiniteHeadRankSuppression.lean \
  -o /tmp/P2NSRSFiniteHeadRankSuppression.olean
```

Exit 0; `todo/G2_2_FINITE_CANONICAL_HEAD_RANK_CHECK_20260913.log` prints exactly
`propext`, `Classical.choice`, `Quot.sound` for all three declarations.
The current source of `P2NSRSCanonicalSourceRankBound.lean` was built into
its project OLean before this check, with its own saved successful log.

The rank is the derivative rank at the canonical base already chosen for
each allocation index. No identification with an external codimension
parameter is smuggled into the theorem. The head is held fixed throughout
the noise limit; K may grow with the head. These results give no uniform
control of the infinite allocation tail, no G_q charge comparison, no
evidence lower bound, and no normalized posterior conclusion. G2-2 remains
in progress.
