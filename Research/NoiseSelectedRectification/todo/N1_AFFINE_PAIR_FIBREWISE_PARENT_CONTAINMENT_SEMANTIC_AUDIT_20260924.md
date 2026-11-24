# N1 affine pair-fibrewise parent containment semantic audit (2026-09-24)

Status: **passed_scoped; literal alignment and kernel replay checked.**

## Literal-object table

| Role | Object | Result |
| --- | --- | --- |
| original index | `p : ℕ × ℕ` | unchanged in tangent trace and cross-image |
| encoded parent | `Nat.pair p.1 p.2` | exactly decodes to `p` |
| parent centre | centre stored by `affineChildBoundaryRefinedAllocation` at the encoded index | same centre as the existing parent square |
| parent cell | `affineChildBoundaryPositiveSquare ... radius (Nat.pair p.1 p.2)` | merely reindexed, not reconstructed |
| tangent interval | second-coordinate interval of that exact parent square | same centre and radius |
| child trace | preimage of `affineJointImage ... p` under `t ↦ globalInv (0,t)` | preserves both `i` and `k` |
| owned tangent base | pair disjointification of interval ∩ child trace | remains within the same parent interval |
| common normal window | `Ioo (-normalRadius) normalRadius` | centred at the literal common normal coordinate zero |
| physical cell | global-coordinate pullback of common normal window × owned base | exact cell used by the prior middleware |

## Containment proof

For a point in the physical cell:

- its normal coordinate lies in `(-normalRadius, normalRadius)`;
- every parent centre has global normal coordinate zero;
- `normalRadius ≤ radius (Nat.pair p.1 p.2)` puts the normal coordinate in
  the parent normal interval; and
- ordered disjointification stays in the same-pair tangent base, whose first
  factor is the parent tangent interval.

These are precisely the two fields of membership in the literal
`affineCoordinateSquare`; pulling back gives membership in the existing
parent physical square.

## Global-coordinate versus local-chart conclusion

There is **no coordinate mismatch at this containment edge**, because both
the child physical cell and parent square are expressed through
`affineSheetGlobalProductCoordinate`.  No theorem here compares the global
coordinate with a centre-dependent selected rank chart.

The latter comparison remains part of the all-index local-bound producer.
Current checked local packages establish it only for their stored first cell.
Therefore this atom closes the set-containment gap but does not close the
all-index analytic producer gap.

## Exact remaining geometric premise

`HasPositiveCommonAffinePairRadius radius` is proved equivalent to a positive
uniform lower bound over all natural indices.  Pointwise positive radii do
not imply it on a noncompact countable family.  The project currently has no
producer for this uniform selected-source/local-square radius.
