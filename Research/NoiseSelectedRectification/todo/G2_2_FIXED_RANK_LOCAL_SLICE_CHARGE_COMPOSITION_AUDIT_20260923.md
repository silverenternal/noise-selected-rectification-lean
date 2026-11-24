# G2-2 fixed-rank local slice-charge composition audit — 2026-09-23

## Scope

`G2_2FixedRankLocalSliceChargeComposition20260923.lean` proves the following
kernel-checked conditional implication.  At a literal zero-fibre anchor, the
positive local `G_q` floor from
`G2_2LocalIntrinsicGqDensityFloor20260923` and the literal
area-to-canonical-charge inequality from
`P2NSRSCanonicalSliceChargeAreaLowerBound20260921` compose for an actual slice
that is **exactly**

```text
local cell ∩ canonical allocated cell k ∩ zero fibre.
```

For every such nonempty slice contained in the returned floor set `U`, and
with an explicitly supplied matching dimension and Hausdorff-area identity,

```text
c * localArea ≤ sliceCharge k
```

holds for a strictly positive `c`.

## What the composition discharges

The new proof derives, rather than assumes:

- containment in the canonical labelled slice, using the exact set equality
  from `G2_2RefinedCanonicalSliceIntersection20260923`;
- agreement of the local anchor label and canonical allocation label, using
  nonemptiness of the common zero subcell; and
- the density lower bound on the actual slice, after its containment in `U`
  is supplied.

It has no `sorry`; focused check:

```sh
lake env lean Research/NoiseSelectedRectification/G2_2FixedRankLocalSliceChargeComposition20260923.lean
```

reported only standard axioms `propext`, `Classical.choice`, and `Quot.sound`.

## Remaining mismatch / explicit assumptions

This does **not** prove that an allocation/refined cell automatically supplies
the needed hypotheses:

1. `U ∈ nhdsWithin (normal-rank locus) x` does not establish that an
   independently selected actual slice is contained in `U`; this remains an
   explicit `actualSlice ⊆ U` premise.
2. Refined and canonical allocations are independent.  The theorem uses their
   literal intersection; it does not put an entire refined zero slice into one
   canonical child.
3. The matching Hausdorff dimension and area identity remain supplied facts.
   Existing rank-partition/area modules can furnish them only on appropriately
   constructed Borel rank pieces; no global single-dimension assertion follows.
4. No nonlinear product-measure, Jacobian, tube, posterior, or NSR-S global
   conclusion follows from this lower bound.

Accordingly this is an atomic G2-2 bridge, not a resolution of the outstanding
measure-level coordinate and cylindrical-envelope interfaces.
