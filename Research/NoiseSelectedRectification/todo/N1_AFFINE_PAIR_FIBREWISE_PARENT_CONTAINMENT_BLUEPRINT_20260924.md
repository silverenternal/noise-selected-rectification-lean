# N1 affine pair-fibrewise parent containment blueprint (2026-09-24)

Status: **passed_scoped after focused serial Lean replay.**

## Target

Produce the literal containment premise required by
`N1AffineFibrewiseDisjointifiedAmbientReassembly20260924` without changing the
original pair `p = (i,k)`.

For every pair:

1. reindex the existing `affineChildBoundaryPositiveSquare` by
   `Nat.pair p.1 p.2`;
2. take its exact tangent interval in the global affine coordinate;
3. intersect that interval with the horizontal tangent trace of the exact
   `affineJointImage A hnonescape hne p`;
4. disjointify those pair-labelled tangent bases;
5. retain one common symmetric normal interval; and
6. prove the physical pullback of the resulting product lies in the same-pair
   parent square.

## Coordinate audit hypothesis

The candidate failure was a mismatch between the one global affine coordinate
and centre-dependent selected rank charts.  It does not affect this set
containment: `affineChildBoundaryPositiveSquare` is definitionally a pullback
of `affineCoordinateSquare` through that same global coordinate.  Moreover,
every affine stratum centre has global normal coordinate zero.

Centre-dependent rank charts still matter upstream when producing local live
inverse-COV and area estimates.  This atom does not identify those charts
with the global coordinate.

## Exact radius condition

A common positive normal interval is retained precisely under

```lean
∃ r > 0, ∀ p : ℕ × ℕ,
  r ≤ radius (Nat.pair p.1 p.2).
```

The pair encoding is bijective, so prove this equivalent to
`∃ r > 0, ∀ n, r ≤ radius n`.  Thus pair reindexing does not conceal the
uniform-radius obligation.

## Promotion boundary

The atom produces the all-pair containment and its measurable tangent bases
conditionally on that common positive radius.  It does not derive the radius
from pointwise selected strict-IFT sources and does not produce the all-pair
local Gaussian bound or uniform finite normal constant.
