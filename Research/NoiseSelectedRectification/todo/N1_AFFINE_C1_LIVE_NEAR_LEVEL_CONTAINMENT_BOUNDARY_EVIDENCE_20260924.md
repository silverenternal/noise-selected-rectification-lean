# N1 affine near-level containment boundary evidence (2026-09-24)

Scope: active second-stage N1/G2 only.

`N1AffineC1LiveNearLevelCandidateContainmentBoundary20260924.lean` proves that
an active refined candidate lies in its own stored local COV source.  Existing
child certificates control a base footprint and zero-slice image, so they do
not supply whole-cell coverage of the promoted two-dimensional allocation.

The module defines the minimal missing pointwise producer: for each point of
each promoted allocated cell, choose an index of a literal refined candidate
containing it.  Existence of this producer is proved equivalent to

```text
nearLevelCanonicalAllocatedRegion ⊆ affineC1LivePhysicalCandidateUnion.
```

Focused and registered aggregate replay passed.  The declaration closure uses
only `propext`, `Classical.choice`, and `Quot.sound`.
