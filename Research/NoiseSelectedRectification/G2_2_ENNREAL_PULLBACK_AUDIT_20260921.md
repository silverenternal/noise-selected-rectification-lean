# G2-2 ENNReal pullback audit

`G2_2RefinedCellActualCOVTransport20260921` obtains an ordinary real integral
identity from the local inverse COV theorem.  Its coordinate measure is the
Lebesgue measure arising from the full-dimensional Euclidean chart and its
integrand includes `|det D Xi|`.  The normal-tube bridge instead requires

```lean
∫⁻ y in cell, physicalWeight y ∂volume =
  ∫⁻ p in coordinateCell, coordinateWeight p ∂(mu.prod nu)
```

where `mu` and `nu` are caller supplied and `coordinateWeight` is an
`ENNReal` function.  Neither chart-target containment, inverse agreement, nor
`C¹` regularity relates those arbitrary measures to ambient volume.  A real
COV equality therefore cannot derive this statement.

The kernel-checked minimal interface is in
`G2_2ENNRealPullbackInterface20260921.lean`:

1. `T` is measurable and `physicalWeight` is measurable;
2. `Measure.map T ((mu.prod nu).restrict coordinateCell) = volume.restrict cell`;
3. on `coordinateCell`, `coordinateWeight p = physicalWeight (T p)`.

The generic theorem
`setLIntegral_eq_setLIntegral_of_map_restrict_eq` proves the desired ENNReal
identity from these facts using `lintegral_map`, and
`HasENNRealCellPullback.hCOV` packages them for the existing bridge.

This is not a new NSR-S consequence.  It identifies the exact missing
measure/density theorem: a future derivation must define the normal/tangent
coordinate map and prove its restricted pushforward formula, including the
Jacobian or Radon--Nikodym factor in `coordinateWeight`.

Validation:

```sh
lake env lean Research/NoiseSelectedRectification/G2_2ENNRealPullbackInterface20260921.lean
```

The printed axiom audit contains only `propext`, `Classical.choice`, and
`Quot.sound`.
