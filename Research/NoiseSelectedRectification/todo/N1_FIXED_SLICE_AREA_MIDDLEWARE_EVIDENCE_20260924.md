# N1 fixed-slice injective-area middleware — 2026-09-24

## 00 — target and exclusion boundary

The target is one fixed normal-coordinate slice of the actual inverse chart,
not a family of level sets.  The middleware must make the map, compact Borel
domain, continuity, injectivity, derivative hypotheses and image-area identity
available in one Lean theorem.  It must not add a coarea axiom, evaluate an
a.e. coarea theorem at the selected target, or state a global Hausdorff law.

## 01 — existing checked inputs

`P2NSRSEuclideanInverseCOV` supplies the actual Euclidean inverse coordinate
and its ambient square-COV identity.  `P2NSRSAreaSqueezeNeighborhood` supplies
one positive closed tangent ball with literal-stratum ownership, injectivity,
positive metric Jacobian and the same slice map.  `P2NSRSFixedLevelSlice`
supplies pointwise `C¹` regularity of that map on an owned ball.

The nonlinear area equality was already proved from those premises in
`P2FixedChartAreaFormula.hausdorff_image_eq_integral_normDet_of_strict_immersion`.
Its proof uses local metric comparisons tending to one; it has no project-local
area/coarea axiom.

## 02 — middleware theorem

`P2FixedChartAreaFormula.exists_owned_inverseTangentSlice_injective_area_interface`
chooses a common positive radius.  For every measurable subcell of its closed
tangent ball it returns, for the same `inverseTangentSlice`:

* `ContinuousOn` and `Set.InjOn`;
* a strict derivative at every point and injectivity of every derivative;
* literal selected-stratum ownership; and
* the exact project-normalised equality
  `euclideanHausdorffMeasure n (tau '' cell) = ∫⁻ cell normDet(D tau)`.

The density is the actual rectangular metric Jacobian
`inverseTangentSliceMetricJacobian`, not an ambient square determinant and not
`normalGram`.

## 03 — kernel check

Run from repository root:

```text
lake env lean Research/NoiseSelectedRectification/P2FixedChartAreaFormula.lean
lake build Research.NoiseSelectedRectification.P2FixedChartAreaFormula
lake env lean scripts/NSRTrustedBoundary.lean
bash scripts/check_nsr_trusted_boundary.sh
```

All commands exited 0.  The focused build completed all 2968 required jobs;
the transitive boundary inspected 14882 `VPSP` declarations.  The printed axiom
audit for the new theorem lists only `propext`, `Classical.choice`, and
`Quot.sound`.

## 04 — consumer mapping

`P2ActualTangentSliceArea.actualZeroSlice` is the same inverse chart with its
normal coordinate frozen at the base value.  That module already transports
the area identity to the literal physical slice, and
`P2N1FixedSliceWeightedAreaCOV20260924` then specializes it to the local
`dH / normalGram` weighted integral.  The new theorem is the missing explicit
map/hypotheses boundary for consumers which need to invoke or audit the
injective area formula before this physical re-expression.

## 05 — remaining boundary

No blocker remains for the compact fixed-slice area middleware.  Still open:
identifying the full nonlinear normal-tube Jacobian in a physical rescaling,
transporting its integrability through the one intrinsic `G_q` budget, and
the resulting countable/global assembly.  None follows from this theorem.
