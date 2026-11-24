# G1-2 anchored/canonical joint-refinement algebra blueprint (2026-09-24)

**State:** local middleware atom proved and kernel-checked. This is not an anchored/canonical allocation bridge and does not instantiate canonical nonescape.

## Lean-facing statement

Let `anchored : ι → Set α`, `slice : α → β`, and `canonical : κ → Set β`. Define

```lean
jointCell anchored slice canonical (i, k) = anchored i ∩ slice ⁻¹' canonical k
```

The independent premises are: each `anchored i` and `slice ⁻¹' canonical k` is measurable; both input families are pairwise disjoint; and `ι, κ` are countable when a measure sum is requested.

The target atoms are Borelness and pairwise disjointness of cross-cells; the exact union
`⋃(i,k), jointCell (i,k) = (⋃i, anchored i) ∩ slice ⁻¹'(⋃k, canonical k)`;
reassembly to the anchored union under explicit image coverage; and countable reassembly for any one measure on `α`. Fixed-left versions expose the local anchored-cell interface.

## Dependency and proof skeleton

Producer-side continuity can provide Borel pullbacks through `G1_2JointRefinementPreimageMeasurability20260924`. A future canonical allocation must separately provide Borel pieces, pairwise disjointness, and coverage of the selected slice image.

1. Intersect Borel anchored cells with Borel pullbacks.
2. For distinct `(i,k)`, use anchored disjointness if `i ≠ j`; otherwise pull back canonical disjointness.
3. Expand membership for the union identity.
4. Invoke `MeasureTheory.measure_iUnion`.

## Failure gate and scope boundary

This result cannot establish image coverage. Pointwise fibre coverage does not prove a whole anchored cell maps into one canonical child. It supplies no canonical nonescape, source transport, common frozen-Haar measure, or project-specific `sliceCharge` inequality. Its measure result applies only after the quantities are represented by the same `Measure α`.

The existing `AnchoredCanonicalSliceBridge` remains an explicit additional structure; this lemma neither constructs nor weakens it.
