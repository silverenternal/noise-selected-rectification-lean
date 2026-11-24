# G2-2 refined/canonical zero-slice intersection audit (2026-09-23)

## Scope

`G2_2RefinedCanonicalSliceIntersection20260923.lean` proves a set-level
bridge between a local cell contained in a zero-fibre-anchored refined source
and the pre-existing promoted canonical allocation.

## Kernel-checked statements

Focused command, run from the lake root:

```sh
lake env lean Research/NoiseSelectedRectification/G2_2RefinedCanonicalSliceIntersection20260923.lean
```

The command succeeded.  The four printed axiom reports contain only
`propext`, `Classical.choice`, and `Quot.sound`; they contain neither `sorryAx`
nor an additional mathematical axiom.

The checked results are:

1. `refinedCell_inter_zeroFibre_subset_anchor_stratum`: a local cell contained
   in the anchored refined source has its zero-fibre restriction in the
   anchor's chosen literal stratum.
2. `anchorLabel_eq_canonicalLabel_of_nonempty_common_zeroSubcell`: when one
   refined cell, one canonical allocated cell, and the exact zero fibre have a
   common point, their independently derived literal stratum labels agree.
3. `localCell_inter_canonicalCell_inter_zeroFibre_eq_inter_slice`: the common
   zero-fibre subcell is literally the local cell intersected with the
   canonical labelled slice.
4. `refinedCell_inter_zeroFibre_eq_iUnion_inter_canonicalSlices`: every local
   zero-fibre restriction is exactly the countable union of these canonical
   slice intersections.

## Boundary

This does **not** place an entire refined local zero slice in one canonical
allocation child.  It deliberately refines that slice by all canonical
children.  It also provides no product-measure transport, Jacobian formula,
normal cylinder, density floor, or area additivity for the resulting pieces.
Those remain separate G2-2/G1 bridge obligations.
