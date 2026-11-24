# Actual affine selected-cell finite-head noise tail (2026-09-26)

## The proved claim

`N2AffineActualSelectedFiniteHeadNoiseTail20260926.lean` proves the first
epsilon-normalized finite-head tail for the **actual** noncomputably
enumerated, least-index selected physical cells of the literal affine NSR-S
witness. For every real `η > 0`, there is an initial head `N` such that,
eventually as `epsilon ↓ 0`,

```text
(∑' n : {n // N ≤ n},
  ∫⁻ z in nearLevelCanonicalAllocatedCell ... n,
    ENNReal.ofReal (residualGaussianLikelihood ... epsilon z)
      ∂affineSheetStandardGaussianPrior).toReal / epsilon < η.
```

The theorem is
`exists_initial_head_eventually_normalized_physicalCell_likelihood_tail_lt`.
Its corollary
`exists_initial_head_uniform_smallNoise_physicalCell_likelihood_tail_lt`
states the interval form explicitly: there are `N` and `epsilon0 > 0`, and
the displayed bound holds for **every** `0 < epsilon < epsilon0`.
It uses the registered Gaussian prior and true finite-noise likelihood; it
does not substitute an explicit alternate allocation or a local chart proxy.

## Atomic proof chain

1. `N2AffineActualNormalMarginalScale20260926.lean` identifies the full normal
   likelihood marginal with its scalar Gaussian-prior integral, proves its
   total mass is at most `C * epsilon`, and proves the mass outside any fixed
   positive normal ball is `o(epsilon)`. It also obtains compact tangent
   Gaussian cores with arbitrarily small complementary mass.
2. The already checked `N2AffineSelectedCompactCoreSourceTube20260926.lean`
   supplies a finite initial head whose true selected cells contain a
   uniform normal tube over each compact tangent core.
3. `N2CommonFrameFiniteHeadProductTail20260926.lean` bounds all later-cell
   product mass by the normal outside-tube mass plus the tangent outside-core
   mass. `N2AffineActualSelectedFiniteHeadNoiseTail20260926.lean` combines
   these estimates, uses disjointness to convert the union into a countable
   sum, and invokes the exact cellwise global-product likelihood identity in
   `N2AffineGlobalPhysicalProductDensity20260926.lean` to return to literal
   physical integrals.

## Checks and limits

From the repository root:

```sh
lake env lean Research/NoiseSelectedRectification/N2AffineActualNormalMarginalScale20260926.lean
lake env lean Research/NoiseSelectedRectification/N2AffineActualSelectedFiniteHeadNoiseTail20260926.lean
```

Both focused checks exit 0. `#print axioms` for the scalar estimates and the
four finite-head declarations reports only `propext`, `Classical.choice`, and
`Quot.sound`. This establishes the affine witness's rank-one finite-noise
head tail. It is not a general nonlinear NSR-S tail theorem, a fixed-cell
posterior limit, or a literal posterior assembly result.
