# Promoted allocation / COV-image boundary (2026-09-25)

The current promoted allocation cell is
`nearLevelCanonicalAllocatedCell ... n = disjointifyCover U n`, where `U n`
is a canonical open physical source.  The available certified facts are:

* `measurableSet_nearLevelCanonicalAllocatedCell`;
* `pairwiseDisjoint_nearLevelCanonicalAllocatedCell`;
* `nearLevelCanonicalAllocatedCell_subset_canonicalSourceOfIndex`;
* the source is a literal metric ball and is contained in the local COV-chart
  source.

The square COV theorem
`integralOn_euclideanLocalInverse_image_eq_integralOn_actualDerivative`
requires a target-coordinate set `C` and the exact equality

```text
nearLevelCanonicalAllocatedCell ... n = Xi '' C.
```

No existing field or theorem supplies this equality.  Disjointification only
intersects/subtracts earlier physical source sets, and therefore preserves
measurability and disjointness but does not preserve the form “inverse-chart
image of a measurable target set”.  The current source inclusion is
insufficient to invoke COV on the allocated cell itself.  Any future bridge
must either prove this exact image decomposition (with target measurability,
chart agreement and `ContDiffAt`) or charge the disjointified remainder via a
separate subset/remainder argument.

This is a genuine interface boundary, not a failed proof search; no new
module was registered from the attempted tautological wrapper because it added
no mathematical content without the missing equality premise.
