# G1-2 compact-core physical rectangle finite-cover evidence

Status: **passed as a compact literal-stratum-core atom.**

`P2ActualPhysicalRectangleCoreCover.lean` closes the previously missing
topological extraction step from the strengthened local physical rectangle
endpoint.

`exists_open_neighborhood_subset_actualPhysicalChargeRectangle` uses the
open part of the selected Euclidean chart inverse.  Its coordinate open set
is the preimage under `WithLp.ofLp` of the product of the two open balls of
the returned radius.  It lies in the returned closed coordinate product, so
its physical image is an open neighbourhood of the literal base point and a
subset of the same physical rectangle.  The rectangle is proved compact and
Borel by the existing local COV APIs:

```text
isCompact_euclideanLocalInverse_image_of_isCompact
measurableSet_euclideanLocalInverse_image
```

`exists_finset_actualPhysicalChargeRectangles_cover_compact_stratum_core`
then applies `IsCompact.elim_finite_subcover` to this open family.  For a
compact `K subset data.stratum alpha`, it returns a finite `t : Finset K`
and a family `R : K -> Set ambient` such that every `R y` is compact, Borel,
and explicitly equal to the F-derived inverse-chart image of a positive
radius closed normal-times-tangent coordinate product.  Its checked coverage
claim is exactly:

```text
K subset union (y in t), R y.
```

The companion theorem
`exists_finset_actualPhysicalChargeRectangles_interior_cover_compact_stratum_core`
retains all of those exact rectangle witnesses and proves the stronger
topological conclusion

```text
K subset interior (union (y in t), R y).
```

It uses the same finite subcover of the previously constructed open sets
`U y`: their finite union is open, contains `K`, and is a subset of the
corresponding rectangle union.  Thus this is an interior statement about the
compact literal-stratum core only, rather than an ambient-head assertion.

This result does not state or imply that those rectangles cover
`nearLevelAllocatedSourceHead`.  That ambient allocated region can contain
off-fibre points, while the finite-cover selector is intentionally indexed
only by points of the literal compact core.  The remaining G1-2/G2-2 work is
therefore the separate measurable ambient redistribution and relative
normal-fibre COV/coarea bridge.

Validation from the Lake root on 2026-09-14:

```text
lake env lean Research/NoiseSelectedRectification/P2ActualPhysicalRectangleCoreCover.lean
```

exited zero. The registered module rebuild

```text
lake build Research.NoiseSelectedRectification.P2ActualPhysicalRectangleCoreCover
```

also exited zero after `8820` jobs. Both the original and strengthened
theorems' printed transitive axiom reports contain only:

```text
propext, Classical.choice, Quot.sound
```

The strengthened theorem is registered in
`scripts/NSRTrustedBoundary.lean`. The separate replay

```text
lake env lean scripts/NSRTrustedBoundary.lean
```

exited zero with:

```text
NSR transitive trusted boundary checked 11179 VPSP declarations
```

Source SHA-256 after the strengthened theorem:

```text
1c369f68083f290d1a0c5ee7c78add8b28e15d601d4466736acd8691efc3b70a
```
