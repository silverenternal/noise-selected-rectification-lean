# G2-2 actual-slice tangent-ball occupancy audit (2026-09-23)

`G2_2ActualSliceTangentBallOccupancy20260923.lean` proves a local statement
which was previously only isolated as an explicit hypothesis of the positive-area
criterion.

For every clean owned stratum anchor `x` and every `ε > 0`, there is `ρ > 0`
such that

\[
 B_T(t_0,\rho) \subset
 (\operatorname{actualZeroSlice}_{x})^{-1}
 \bigl(B_X(x,\epsilon)\cap Z\bigr).
\]

The proof is constructive from existing NSR-S APIs:

1. the Euclidean local inverse is strictly differentiable at the coordinate
   anchor, so the actual frozen-normal slice is continuous there;
2. the local inverse returns the tangent base to `x`;
3. continuity supplies the ambient-ball preimage radius;
4. local agreement with the fixed-level inverse and owned C¹ slice ball places
   the same sufficiently small image in the literal owned stratum, hence in
   `zeroFibre`.

Focused replay:

```sh
cd /home/hugo/codes/noise-selected-rectification-lean
lake env lean G2_2ActualSliceTangentBallOccupancy20260923.lean
```

The replay succeeds and the declarations report only standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`); the source contains no `sorry`.

## Scope boundary

This proves occupancy for the **preimage of a literal ambient ball** around its
own anchor.  It does not prove that the tangent ball lies in a particular
canonical allocated subcell, nor in the intersection of that subcell with the
local slice.  The Lindelöf/least-index disjointification can cut an open local
slice into Borel pieces with empty own trace.  The existing formal
countermodel `P2LeastIndexOwnTraceProductSaturationCountermodel.lean` proves a
nonempty later allocated cell with empty own zero trace and rules out its
same-cell product saturation.  Therefore canonical ownership and the new
local occupancy theorem cannot be composed without an explicit relative-open
(or equivalent positive tangent-measure) allocation certificate.

Consequently `G2_2FixedRankLocalizedPositiveArea20260923.lean` can consume this
result only after its `tangentCell` is identified with, or shown to contain,
the displayed actual-slice preimage ball.  No G2-2 parent status changes.
