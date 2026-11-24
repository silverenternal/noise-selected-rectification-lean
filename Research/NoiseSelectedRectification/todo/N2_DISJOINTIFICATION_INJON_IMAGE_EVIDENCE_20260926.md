# N2 disjointification `InjOn` image evidence (2026-09-26)

`image_disjointifyCover_eq_of_injOn` strengthens the conditional image
characterization: global injectivity of the chart is unnecessary.  It is
enough that the map is injective on the union of the source cover.  The proof
shows that the canonical finite-prefix source disjointification commutes with
image under this restricted injectivity.

This is a conditional transport middleware theorem.  It does not assert that
the current NSR allocation supplies `InjOn`; the generic physical image
blocker remains active.  It is intended for callers that can prove injectivity
on the actual covered source (for example, a single valid chart domain).

Focused verification:

```sh
lake env lean Research/NoiseSelectedRectification/N2DisjointificationImageCharacterization20260926.lean
```

passes with only `propext`, `Classical.choice`, and `Quot.sound`.

The same module also proves
`pairwiseDisjoint_image_disjointifyCover_of_injOn`: restricted injectivity
transports pairwise disjointness of the source pieces to their image pieces.
This is the exact disjointness interface needed by an image-side owner-budget
caller, but the current allocation still has to supply `InjOn`.

The module also proves `tsum_measure_image_disjointifyCover_fiber_le_owner_region`.
Under the same source-union `InjOn` certificate, plus measurability of each image
piece and containment in the corresponding owner region, the repeated-label
fibrewise measure tsum is bounded by that owner region's measure.  This is still
conditional middleware: the current NSR allocation has not supplied `InjOn`,
image measurability, and owner containment as one complete physical certificate.

The module also proves `tsum_measure_image_disjointifyCover_fiber_le_owner_region`.
Under the same source-union `InjOn` certificate, plus measurability of each image
piece and containment in the corresponding owner region, the repeated-label
fibrewise measure tsum is bounded by that owner region's measure. This is still
conditional middleware: the current NSR allocation has not supplied `InjOn`,
image measurability, and owner containment as one complete physical certificate.
