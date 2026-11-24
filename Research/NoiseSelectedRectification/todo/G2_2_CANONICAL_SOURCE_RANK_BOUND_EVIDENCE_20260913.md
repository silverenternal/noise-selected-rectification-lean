# Actual canonical source and allocated-cell rank bounds

`P2NSRSCanonicalSourceRankBound.lean` proves
`exists_canonicalSource_mass_le_noise_pow_rank` for the whole actual
`reciprocalGridCanonicalOwnedCOVCellSource`, and
`exists_canonicalAllocatedCell_mass_le_noise_pow_rank` for the unchanged
`nearLevelCanonicalAllocatedCell` at each index.

For every fixed source/index there exists a finite nonnegative K such that
its actual Gaussian-prior likelihood mass is at most
`K * epsilon^(rank DF(base))` for every positive epsilon. No smaller inverse
cell replaces the source, and no chart, C1 certificate, budget, or mass
inequality is supplied by the caller.

The actual reciprocal-grid certificate supplies source inclusion and its
positive Jacobian lower bound r. Let φ be its actual ambientized forward
chart. The continuous image `φ '' closedBall base r` is compact and contains
the full source image. Square COV, the projection contraction bound for the
true residual, and Gaussian prior weight ≤ its normalizing constant give
`K_source = (prior.normalizingConstant / r) * K_compact_image`. The compact
Gaussian bound is the existing Haar/product scaling theorem. Integrability
is proved on the closed ball before using integral monotonicity; no bound is
obtained from a totalized nonintegrable integral.

The allocated-cell estimate uses its existing subset relation to that exact
source and the actual Gaussian-density conversion on both measurable sets.
The rank is evaluated at the existing canonical base for that index.

Focused command from repository root:

```text
lake env lean Research/NoiseSelectedRectification/P2NSRSCanonicalSourceRankBound.lean \
  -o .lake/build/lib/lean/Research/NoiseSelectedRectification/P2NSRSCanonicalSourceRankBound.olean
```

Exit 0. `todo/G2_2_CANONICAL_SOURCE_RANK_BOUND_CHECK_20260913.log` prints exactly
`propext`, `Classical.choice`, `Quot.sound` for both theorems.

These are per-source/per-cell constants, uniform only in epsilon. No
summability of K over indices, uniform comparison to intrinsic slice
charges, normalized posterior law, or global tail theorem is claimed.
`GaussianPriorCompatibility` specifies an actual positive Gaussian-density
measure; a probability normalization is not needed for these inequalities.
