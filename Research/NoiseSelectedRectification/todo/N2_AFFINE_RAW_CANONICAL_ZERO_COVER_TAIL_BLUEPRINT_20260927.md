# Independent affine zero-fibre canonical allocation and Gaussian tail

`P2NSRSGlobalPhysicalCover` already constructs a countable least-index
allocation of **original zero-fibre canonical source balls** without the
stronger near-level nonescape predicate. Specialize that generic construction
to the affine sheet and transport each source/cell through the exact global
normal/tangent coordinate. Name this family `affineZeroCover...` to avoid any
identification with `nearLevelCanonicalAllocatedCell`.

The global zero-fibre allocation covers every affine zero-line point. Each
physical source is an open Euclidean disk. For any compact tangent core `K`,
Lindelöf's chosen countable enumeration has a finite raw-source subcover of
`{0}×K`; openness yields a positive normal tube, and least-index
`disjointifyCover` promotes it to an initial selected head. Later cells avoid
that tube by pairwise disjointness.

Under the standard product Gaussian prior, the later-cell sublevel set
`|a|≤t` for `t<δ` is contained in a single normal strip times `Kᶜ`. The
verified normal Gaussian density ceiling gives a factor proportional to `t`;
tangent Gaussian tightness makes its coefficient arbitrarily small after one
finite head. Feed this estimate to the restricted Gaussian likelihood theorem
to obtain the normalized `likelihood/epsilon` finite-head tail. This uses no
canonical near-level nonescape premise. Its allocation still need not cover
any full near-level strip, so it does not discharge `HasCanonicalNearLevelNonescape`.

A true posterior bounded-Lipschitz conclusion additionally needs common
normalization and fixed-cell limits on this *same zero-cover allocation*.
Check existing posterior/evidence interfaces before claiming a posterior
result; keep the raw tail theorem independent of any near-level allocation.

Blueprint written before Lean. Completed in
`N2AffineZeroCoverCanonicalAllocation20260927.lean`,
`N2AffineZeroCoverGaussianTail20260927.lean`, and
`N2AffineZeroCoverPosteriorTail20260927.lean`. The independent allocation is
the exact physical preimage of the existing original
`globalCanonicalAllocatedCell` from `P2NSRSGlobalPhysicalCover`; it has no
`hnonescape` parameter and is not definitionally the near-level allocation.
The focused Lean checks pass. Every printed theorem uses only `propext`,
`Classical.choice`, and `Quot.sound`, with no `sorryAx`.

The standard product-Gaussian likelihood divided by `epsilon` has an
arbitrarily small finite-head tail. The genuine affine posterior gives the
same independent selected tail arbitrarily small mass, and an initial finite
head approximates its ambient integral uniformly for all unit bounded-
Lipschitz tests. This finite-head BL approximation uses the exact posterior
product factorization and normal concentration, while the full ambient BL
limit is already supplied by `N3AffineActualPosteriorPhysicalLaw20260926`.
No near-level nonescape or equality with its promoted cells is inferred.
