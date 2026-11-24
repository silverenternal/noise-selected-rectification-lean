# N1 cross-indexed multiplicity obstruction blueprint (2026-09-24)

## Target

Test whether the two facts already available after the affine cross-indexed
source charge atom are sufficient to produce the summable allocation control
needed by the global N1 tail consumer:

1. a canonical-child charge sequence `b k` is summable; and
2. every retained cross-indexed contribution `a (i, k)` is bounded by its
   canonical-child charge `b k`.

## Atomic countermodel

Let `b 0 = 1` and `b k = 0` for `k ≠ 0`, and let
`a (i, k) = b k`.  Then `b` has finite support and is summable, and the
pointwise child-charge inequality holds with equality.  But the pair-indexed
family `a` restricts along `i ↦ (i, 0)` to the constant sequence `1`, so it
is not summable.

## Meaning for N1

`N1AffineCrossIndexedSliceCharge20260924` retains `(i, k)`.  A sum over
anchored indices may therefore charge the same canonical child repeatedly.
The existing intrinsic budget and `sliceCharge` summability control only the
`k` index.  A global composition needs an additional proved incidence bound:
for example, summable weighted multiplicity in `i` for each `k`, or a
pairwise-disjoint ambient/source reassembly that permits each canonical slice
to be charged once.

## Falsification / scope gate

The countermodel is an abstract nonnegative countable-family statement.  It
does not instantiate the NSR-S affine sheet and does not refute a strengthened
theorem carrying an incidence/reassembly premise.  It supplies no normal-tube
COV, global coarea formula, posterior result, or tail estimate.
