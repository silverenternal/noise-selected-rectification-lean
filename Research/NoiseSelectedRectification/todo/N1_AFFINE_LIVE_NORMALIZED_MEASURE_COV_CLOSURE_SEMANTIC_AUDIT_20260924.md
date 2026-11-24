# N1 affine live normalized measure-COV closure semantic audit (2026-09-24)

## Literal measure evaluation

The corrected measure bridge first rewrites with the proved exact measure
equality to the aligned physical numerator.  It then evaluates that same
measure on the literal preimage of `S`; restriction intersection is exactly
`P.cell ∩ selectedMap ⁻¹' S = B_S`.

The live bridge unfolds the exact live measure and evaluates it on `S`;
restriction intersection is exactly `selectedCell ∩ S`.

No density, reference measure, cell, map, centre, or set-intersection order is
changed.

## Closure audit

The final theorem keeps every parent hypothesis of
`lintegral_affineAlignedPhysicalSubset_eq_liveSelected_inter` unchanged.  It
quantifies that verified subset equality over all measurable `S`, yielding
the precise `HasAffineAlignedMeasurableSubsetCOV` certificate.  The normalized
identity is then the registered consequence of that certificate and the same
map measurability hypothesis.

## Boundary

The result is conditional on the displayed parent inverse-COV hypotheses.
It does not manufacture integrability or live-density measurability from the
bare aligned cell.  It proves equality of algebraically normalized measures;
probability status needs positive finite common mass.

## Verification status

The first root focused replay reached only two intersection-order differences
created by `Measure.restrict_restrict`.  They were closed with commutativity of
set intersection.  The repaired module then passed focused replay; all three
printed endpoints use only `propext`, `Classical.choice`, and `Quot.sound`.
This is a syntactic set-order repair; all literal measures, maps, densities,
cells, and hypotheses remain unchanged.  Registration and the full
trusted-boundary replay have now passed.
