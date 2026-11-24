# R7 fixed-reference signed-variation API audit

`Measure.variation_withDensityᵥ` gives the exact vector-measure variation
formula used here. `MeasureTheory.withDensityᵥ_toReal` and
`MeasureTheory.withDensityᵥ_sub` prove the positive-density conversion.

The checked bridge stops at `VectorMeasure.variation`. Mathlib's
`SignedMeasure.totalVariation` is Jordan-decomposition based and the searched
API exposes no theorem identifying it with vector variation for real signed
measures. Therefore this middleware does not claim event-supremum TV or a
Jordan-total-variation formula. That missing identification is explicit,
rather than hidden in a rewrite.
