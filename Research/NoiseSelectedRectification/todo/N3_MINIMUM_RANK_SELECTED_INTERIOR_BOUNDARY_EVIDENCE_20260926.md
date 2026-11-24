# N3 minimum-rank selected-interior boundary (2026-09-26)

`N3MinimumRankSelectedInteriorBoundary20260926.lean` checks the next proposed
incidence step after the unconditional first-cell positive floor.

The first canonical source's centre is a zero-stratum point, but its rank is
not selected by a minimum-rank rule. The registered periodic mixed-codimension
NSR-S skeleton has derivative normal rank `1` on its sheet and `2` at an
isolated zero point; `periodic_mixed_zero_rank_values` checks both values.
No theorem in the opaque Lindelof enumeration states that its first chosen
source is centred on the rank-`1` sheet.

The stronger claim that some minimum-rank zero point is interior to an actual
selected cell also needs an additional geometric argument. For the literal
`disjointifyCover U`, any point in `closure (U 0)` lies outside the interior of
every later cell. The file specializes this fact to
`nearLevelCanonicalAllocatedCell`. A concrete two-ball real cover has first
source `ball 0 1` and second source `ball 1 1`: point `1` belongs to the
second allocated cell but to no allocated-cell interior, because it lies on
the first source boundary. Both source balls have their own centres, and the
later centre itself is the blocked point.

This is an allocation-level counterexample to deriving interior occupancy
from open-source coverage, source-centre incidence, and least-index ownership.
It is **not** an instantiated mixed-rank NSR-S counterexample for the opaque
`Classical.choose` allocation: no file proves that its first source boundary
contains the entire minimum-rank locus. Conversely, current premises do not
prove that a minimum-rank point avoids all earlier source closures. The
selected-cell route therefore remains conditional at the minimum-rank
exponent. The full-evidence minimum-rank floor itself is already proved by
`P2NSRSLocalEvidenceLower.exists_minimumRank_fullEvidence_floor`, using a local
physical rectangle independently of selected-cell interior.

Focused check:

```text
lake env lean Research/NoiseSelectedRectification/N3MinimumRankSelectedInteriorBoundary20260926.lean
```

Passed. All six printed theorem axiom sets contain only `propext`,
`Classical.choice`, and `Quot.sound`; none contains `sorryAx`.
