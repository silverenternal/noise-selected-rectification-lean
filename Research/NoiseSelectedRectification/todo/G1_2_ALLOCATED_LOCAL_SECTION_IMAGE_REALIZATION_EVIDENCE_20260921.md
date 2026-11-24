# Evidence: G1-2 allocated local-section image realization (2026-09-21)

## Registered kernel theorem

`G1_2AllocatedLocalSectionImageRealization20260921.lean` registers
`allocated_local_section_pullback_owned_area`.

For one `nearLevelAllocatedRectanglePiece`, the theorem assumes:

1. literal measurability of the allocated piece;
2. fibre-purity of that piece;
3. a measurable tangent cell and its all-radius tangent-ball containment;
4. both pointwise directions of an actual-zero-slice section realization;
5. an explicit Borel common coordinate window, target inclusion, and local
   actual-slice/chart-inverse agreement; and
6. containment of the allocated piece in the resulting actual-slice window
   image.

It derives the exact allocated-piece equality with the actual zero-slice image,
the Borel tangent pullback and exact re-image, equality of the canonical owned
physical base with that allocated piece, and the local normal-Gram weighted
Hausdorff area identity.

## Validation

```text
lake env lean Research/NoiseSelectedRectification/G1_2AllocatedLocalSectionImageRealization20260921.lean
```

passed. Its printed axiom closure is only
`propext`, `Classical.choice`, and `Quot.sound`; in particular it contains no
`sorryAx` or custom axiom.

## Scope

This composes two existing checked interfaces: the minimal fibre-pure,
two-sided allocated-to-slice image realization and the fixed-source Borel/area
atom. It does **not** construct fibre purity, a local section, the common
window, image containment, or an allocation-to-window transport theorem from
NSR-S hypotheses. Those remain the G1-2/G2-1 geometric obligations. Both
parent gates remain `in_progress`.
