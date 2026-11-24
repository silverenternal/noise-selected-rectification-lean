# N1 area-squeeze neighborhood: implementation evidence

New implementation: `P2NSRSAreaSqueezeNeighborhood.lean`.
Proof plan: `todo/P2_N1_AREA_SQUEEZE_NEIGHBORHOOD_BLUEPRINT.md`.

## Proved improvement

`exists_posRadius_owned_areaSqueeze_neighborhood` derives a **positive**
radius at the literal inverse-chart tangent base. Its closed ball is a
neighborhood, compact and Borel, is injectively mapped into the owned stratum,
and has the live continuous positive Jacobian window and strict remainder.

`exists_posRadius_areaSqueeze_on_all_measurable_subcells` chooses the radius
before the subcell. Every Borel subset inherits injectivity, ownership, both
normalized Hausdorff mass bounds, Jacobian a.e. measurability, and both
Jacobian integral bounds. This preserves the actual chart and measure under
later disjoint refinements.

The earlier existential area-squeeze statement did not export that its cell
contains a neighborhood. That statement alone cannot supply a cover, since
the displayed pointwise properties also hold on the empty set. This new
theorem closes that interface gap without positing a radius as F-side input.

## Verification

From `/home/hugo/codes/noise-selected-rectification-lean`:

```text
lake env lean Research/NoiseSelectedRectification/P2NSRSAreaSqueezeNeighborhood.lean \
  -o /tmp/P2NSRSAreaSqueezeNeighborhood.olean
```

Exit code `0`. Both named declarations report exactly `propext`,
`Classical.choice`, `Quot.sound`; no `sorryAx` or new analytic axiom.
The module is also registered in `lakefile.lean` and imported by
`scripts/NSRTrustedBoundary.lean`.

## Still required

For an exact area identity, shrinking neighborhoods for each tolerance must
be assembled on a fixed integration domain, with compatible chart transitions
and the live tangent Jacobian. A `delta → 0` argument on different cells does
not do this. No generic area/coarea or uniform physical-cell `G_q` theorem is
claimed; G2-1 remains `in_progress`.
