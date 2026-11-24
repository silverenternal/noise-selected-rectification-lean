# N2 base agreement window evidence (2026-09-26)

Lean atom: `Research/NoiseSelectedRectification/N2BaseEuclideanAgreementWindow20260926.lean`.

For each canonical index `(alpha, x)` with `x` in the literal stratum, the
module obtains a radius from the Euclidean inverse/topological chart inverse
germ agreement. It intersects the existing canonical owned source with the
inverse image of that coordinate ball. The resulting physical window is open,
Borel, contains `x`, stays in the original owned source, preserves the
stratum-recognition equivalence, and has pointwise inverse agreement throughout
its coordinate image. The Euclidean coordinate is already globally `C¹` by
`contDiff_euclideanRankSelectedProductCoordinate`.

Selecting these radii before countable extraction yields a family covering the
**exact zero fibre**, because every zero-fibre point is itself a literal
stratum base. The proved cover is
`zeroFibre_subset_iUnion_canonicalSelectedAgreementWindow`.

This atom does **not** give the fixed positive near-level cover needed for the
F-side promoted allocation. The existing `HasCanonicalNearLevelNonescape`
places each near-level point in some original canonical source, whereas the
new agreement window is a possibly smaller neighbourhood of that source's
stratum base. A point of an original source need not lie in the chosen inverse
agreement preimage. A separate refined-window nonescape theorem or a new
pointwise inverse construction is required before Lindelöf/disjointification
can retain the old residual level, owner, and `Gq` charge as an N2 allocation.

Verification: `lake env lean
Research/NoiseSelectedRectification/N2BaseEuclideanAgreementWindow20260926.lean`
from the repository root exited 0. The printed axioms for the main existence
theorem are `propext`, `Classical.choice`, and `Quot.sound`.
