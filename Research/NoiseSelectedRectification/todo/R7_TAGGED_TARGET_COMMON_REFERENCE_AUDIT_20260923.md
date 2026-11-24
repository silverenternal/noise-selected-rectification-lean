# R7 tagged manuscript-coordinate common-reference audit (2026-09-23)

`R7TaggedTargetCommonReference20260923.lean` resolves one concrete transport
representation issue.  The tagged target space has a real-valued sign
coordinate and is singular with respect to ambient three-dimensional Lebesgue
measure.  Its correct reference is therefore

```lean
r7TaggedTargetReference :=
  Measure.map squareSignJointMap (volume.prod volume)
```

rather than ambient Lebesgue measure.

The module proves that the raw full tagged target is a `withDensity` measure
on this reference, with density `r7TargetJointSquareDensity L beta univ t u`,
and that the actual full physical posterior after normal skew and tagged
square/sign map is the corresponding density scaled by the physical reciprocal
normalizer.

This is a full-posterior coordinate-law representation only.  It does **not**
transport the selected-head candidate through the coordinate map, construct
its target density, or identify a posterior/candidate coordinate `L¹` error.
Thus it does not replace the closed physical common-reference density-TV
identity and does not add a manuscript-coordinate candidate convergence
claim.
