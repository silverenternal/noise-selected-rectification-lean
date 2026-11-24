# R7 target tagged-square branch mass evidence — 2026-09-23

## Scope

`R7TargetTaggedSquareBranchMass20260923.lean` proves only finite-window,
unnormalised raw-measure facts for the two sign-tagged square-coordinate target
images.  It does not assert a posterior identification, a full unbounded
coordinate-law equality, a tail rate, or total-variation convergence.

## New checked atoms

* `map_tagPos_r7TargetSquareCoordinateBranch_isFinite` and
  `map_tagNeg_r7TargetSquareCoordinateBranch_isFinite`: each tagged image is a
  measurable image of its already finite literal positive or negative target
  branch.
* `taggedSquareBranch_mass_eq_targetSquareAnnulus_mass`: at the canonical
  interval `[1/(n+1), n+1]`, the sum of tagged-image masses equals exactly the
  product-Lebesgue target density restricted to the corresponding strictly
  positive square annulus.
* `tendsto_taggedSquareBranch_mass`: those finite tagged sums converge to the
  total mass of `r7TargetJointMeasure L beta J`, using the separately proved
  nullity of the zero first-coordinate fibre and monotone annulus exhaustion.

The equality of the annulus with the union of its positive and negative
branches is proved in the new module; no unproved sign aggregation is used.

## Focused verification

```text
lake env lean Research/NoiseSelectedRectification/R7TargetTaggedSquareBranchMass20260923.lean
```

passed on 2026-09-23.  The emitted `#print axioms` lines for the two finite
image theorems and the exhaustion theorem contain only
`propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` occurs.
