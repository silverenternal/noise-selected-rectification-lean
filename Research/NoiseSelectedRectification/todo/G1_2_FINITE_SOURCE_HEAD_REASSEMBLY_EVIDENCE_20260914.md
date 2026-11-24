# G1-2 finite source-head allocation reassembly evidence

Status: **passed as a finite bookkeeping predecessor; G1-2 remains in
progress.**

`P2NSRSFiniteSourceHeadRefinement.lean` uses no replacement atlas or tail
object. For a `Finset` of already-derived canonical source indices, it defines

```text
head = nearLevelCanonicalAllocatedRegion inter canonicalSourceHeadRegion,
tail = nearLevelCanonicalAllocatedRegion \\ head.
```

It proves that both sets are Borel, that they are disjoint, and that their
union equals the original promoted near-level allocation. For every
integrable vector-valued observable, the theorem
`integralOn_nearLevelCanonicalAllocatedRegion_eq_sourceHead_add_sourceTail`
then gives the exact corresponding set-integral identity. This supplies the
finite-head Borel intersection/reassembly component required by the current
G1-2 redistribution blueprint.

Validation from the Lake root on 2026-09-14:

```text
lake env lean Research/NoiseSelectedRectification/P2NSRSFiniteSourceHeadRefinement.lean
```

exited zero. The printed transitive axiom report for the integral-reassembly
theorem was exactly:

```text
propext, Classical.choice, Quot.sound
```

The module SHA-256 is
`d02295a09fd3b5bdf25124a5ab3f823ec7c6bd23016fb3049ef5443baea6df37`.
It is also registered in the project trusted-boundary import/required-module
list for the aggregate replay.

## Boundary

This is only an exact finite set decomposition. It does not split a source
head into a charge-bearing local-rectangle partition, prove a relative
normal-fibre coarea formula for a Borel physical subcell, identify a
zero-normal section with literal Hausdorff charge, or establish countable
one-time `G_q` accounting. Therefore it does not prove the literal `G_q`
to physical cell-integral bridge and does not promote G1-2 or G2-2.
