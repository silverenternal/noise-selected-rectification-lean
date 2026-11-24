# N2 indexed budget and physical-cell interface audit (2026-09-13)

## Findings

The repository already contains an indexed physical allocation.  In
`P2NSRSNearLevelPhysicalAllocation.lean`,
`nearLevelCanonicalAllocatedCell n` is measurable and the family is pairwise
disjoint; its union covers the derived residual near-level set.  The finite
head refinement in `P2NSRSFiniteSourceHeadRefinement.lean` gives an exact
head/tail decomposition inside this same allocation and an integrable
set-integral union identity.  Thus the indexing, measurability,
disjointification, and finite-head bookkeeping interfaces are available.

`P2NSRSIntrinsicGqBudget.lean` supplies the literal stratum masses
`closedGridIntrinsicGqStratumMass` and proves that a finite global
`HasClosedGridIntrinsicGqBudget` makes each mass finite.  This budget is
indexed by the literal stratum label, while the physical allocation is indexed
by `n : ℕ` (and each source internally carries a sigma index).  No theorem in
the current tree maps an allocation index `n` to a stratum label together with
an estimate of its Gaussian cell integral.

## Exact remaining obligation

The missing consumer is a theorem with the following quantifiers:

```text
∃ K < ∞, ∀ admissible ε, ∀ n,
  ∫⁻ x in nearLevelCanonicalAllocatedCell ε n,
      gaussianPrior x * residualGaussianLikelihood ε x
    ≤ K * ε^q * closedGridIntrinsicGqStratumMass (owner n).
```

It must additionally provide an owner map (or a per-owner child budget whose
`tsum` is bounded by the owner mass).  Pairwise disjointness alone only
justifies summing already-proved cell estimates; it does not produce those
estimates.  Likewise, the finite-head theorem gives no bound on the head
integrals and cannot identify the complement tail with an intrinsic stratum
mass tail.

The existing `P2UniformCellIntegralBudget` API accepts exactly such a
noise-independent indexed budget as an input.  Supplying that field as an
assumption would restate the obligation, so it cannot promote N2.  The
pointwise inequality `residualGaussianLikelihood ≤ 1` remains only a Gaussian
domination atom.  Consequently N2/G2-2 stays `in_progress`; the available
allocation and finite-head results are supporting interfaces rather than a
geometry-to-`G_q` proof.

## Trusted-boundary note

This audit is documentation only and introduces no Lean declarations or
axioms.  The cited allocation and intrinsic-budget declarations have already
been focused-checked with the project trusted-boundary script.
