# Evidence — fixed-anchor local slice-charge composition (2026-09-23)

## Registered Lean result

`G2_2FixedRankLocalSliceChargeComposition20260923.lean` is registered in both
`FlowAArchitectureProofs` source lists and in `scripts/NSRTrustedBoundary.lean`.
Its sole exported theorem,
`exists_fixedRankLocal_actualSliceArea_charge_lower_bound`, is focused-compiled
with:

```sh
lake env lean Research/NoiseSelectedRectification/G2_2FixedRankLocalSliceChargeComposition20260923.lean
```

The focused Lake module build (`lake build Research.NoiseSelectedRectification.G2_2FixedRankLocalSliceChargeComposition20260923`) also passed (2,986 dependency jobs). The compiler accepted it and the printed axiom report contains only
`propext`, `Classical.choice`, and `Quot.sound`.

## Checked statement and semantic review

At a zero-fibre anchor `x` in a literal stratum, the theorem obtains an
`ENNReal` constant `c > 0` and a set `U` in the relative neighbourhood filter
of the anchor's normal-rank locus. For every allocation index `k`, it proves
`c * localArea ≤ sliceCharge k` only when all of these premises are present:

1. `actualSlice = cell ∩ allocatedCell k ∩ zeroFibre` literally;
2. `actualSlice ⊆ U` literally;
3. `actualSlice.Nonempty`;
4. the anchor's chosen-stratum dimension equals the supplied `n`; and
5. `euclideanHausdorffMeasure n actualSlice = localArea`.

The proof uses nonemptiness with the preceding exact intersection theorem to
derive equality of the anchor and allocation labels. It then derives the
canonical labelled-slice containment and rewrites the dimension premise before
applying the previously registered area-to-charge theorem.

The term does not assume or prove a global fixed-rank property of the slice:
the relative-neighbourhood provenance of `U` is retained, while literal slice
containment in `U` remains a caller premise. This distinction is intentional.

## Disposition

The atom removes only the repeated manual glue between three conditional
interfaces. It supplies no construction of its containment, nonemptiness,
dimension, or area premises, and no product-measure/Jacobian, normal-cylinder,
envelope, physical-mass, tail, or NSR-S result. G2-2 remains `in_progress`.
See `G2_2_FIXED_RANK_LOCAL_SLICE_CHARGE_COMPOSITION_AUDIT_20260923.md` for the
full mismatch record.
