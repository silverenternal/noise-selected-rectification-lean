# Periodic canonical matching-scale localization: source-ball split

Status (2026-09-27): the sheet-centered branch, the isolated-centered branch,
and the selected-tail likelihood consumer are proved in
`N2PeriodicCanonicalBallProjection20260927.lean` and
`N2PeriodicCanonicalBallTailConsumer20260927.lean`, including focused Lean
checks and printed axiom audits. Every canonical selected-allocation theorem
retains the explicit `HasCanonicalNearLevelNonescape` premise. This premise
has **not** yet been produced unconditionally from the literal periodic F.

The original `nearLevelCanonicalAllocationSource` is exactly a reciprocal-grid
Euclidean ball about the chosen stratum base, not an arbitrary open set. Its
first-index disjointification is the original canonical selected cell.
For a ball centered on the sheet `y=0`, orthogonal projection `(s,y)↦(s,0)`
decreases distance to the ball center. Hence the projected zero stays in the
same raw source. If it is removed from selected cell `n`, the least-index
disjointification lemma places it in an earlier selected cell. The actual
`selectedBoundaryOwnerZeroTrace n` therefore contains this endpoint. On the
physical sheet tube `|y|≤1/2`, the literal periodic residual
`F(s,y)=(y sin(πs),y(y−1))` satisfies `|y|≤2‖F(s,y)‖`. A selected point
with `‖F‖≤t` thus lies in the radius `3t` thickening of the **same-index**
sheet-zero owner trace. All four claims are Lean-proved.

For an isolated-centered source, the natural projection is its center
`(k,1)`, which certainly stays in the same ball. The reciprocal-grid radius is
`1/(gridIndex(k)+1)`. `gridIndex(k)` belongs to each base point and is not
the allocation enumeration index: a finite selected head cannot remove all
possible radius-one balls. The certificate does imply `gridIndex(k)≥1`
uniformly, so the radius is at most `1/2` and the ball lies in the
isolated-height band. On the radius-one ball the needed estimate would be
false geometrically: points
`(k,a)` with `a↓0` have residual tending to zero while remaining distance
nearly one from `(k,1)`. Even adding the sheet frontier zero `(k,0)` does
not repair a linear-scale bound: take `a↓0` and
`s=k+(1/2)√a`; these points are inside the radius-one ball, have residual
`O(a)`, and are distance of order `√a` from that frontier zero. Thus the
radius-one case is a real geometric obstruction to a uniform matching-scale
bound. The actual COV certificate excludes it: Lean proves the unit ball
contains `(k,1/4)` and `(k,3/4)`, which have the same periodic forward value;
at the isolated full-rank base, equality of F-values gives equality of the
actual rank-selected chart values, contradicting the certificate's `InjOn`
clause. Hence every isolated source has radius at most `1/2`, for every k.

On those half-balls, the existing sine lower bound and `y≥1/2` give the
uniform error bound `dist((s,y),(k,1))≤3‖F(s,y)‖`. The ball center belongs
to its own or an earlier selected zero-owner cell. For each selected point
with `‖F‖≤t`, Lean proves either membership in the same-index full owner
incidence at radius `4t` or membership in the literal off-sheet region.
The countable union version keeps the original canonical selected tail.

`N2PeriodicCanonicalBallTailConsumer20260927.lean` combines this union
inclusion with the proved arbitrary-small Gaussian prior charge of the
same owner incidence. The factor four is included in the charge coefficient.
A Gaussian shell estimate yields an arbitrarily small normalized likelihood
tail inside the sheet tube; the independently proved off-sheet likelihood is
`o(ε)`. The resulting full selected-tail theorem is a second proof through
owner incidence, conditional on `HasCanonicalNearLevelNonescape`. The
repository's previous compact-core physical route has the same condition.

The remaining F-side gate is the actual canonical near-level nonescape
certificate. `N2PeriodicCanonicalNonescapeProducer20260927.lean` proves it
from a stated phase-band coverage premise, but does not prove that premise
unconditionally for the literal canonical COV source family.
