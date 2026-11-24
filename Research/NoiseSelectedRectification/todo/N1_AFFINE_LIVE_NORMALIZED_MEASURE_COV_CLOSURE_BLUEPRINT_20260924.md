# N1 affine live normalized measure-COV closure blueprint (2026-09-24)

## Measure-value bridges

For a measurable selected set `S`:

1. rewrite `affineCorrectedExplicitCellMeasure` with the proved equality to
   the aligned physical numerator measure;
2. use `withDensity_apply` and `Measure.restrict_restrict` to identify its
   value on `selectedMap ⁻¹' S` with the aligned physical set integral on
   `B_S`;
3. unfold `affineLiveSelectedCellMeasure` and use the same two measure API
   lemmas to identify its value on `S` with the live set integral on
   `selectedCell ∩ S`.

The subset COV producer equates exactly these two integrals.

## Final closure

Under the unchanged parent inverse-COV hypotheses, quantify the producer over
all measurable `S` to construct
`HasAffineAlignedMeasurableSubsetCOV P prior epsilon`.  Feed this certificate
and the same selected-map measurability proof to
`map_affineNormalize_correctedExplicit_eq_normalized_liveSelected_of_subsetCOV`.

Return both the subset certificate and the normalized measure-map equality so
the endpoint exposes the complete dependency without hiding the remaining
parent hypotheses.

## Boundary

`affineNormalizeMeasure` is algebraic normalization.  This closure proves an
exact normalized-measure identity.  Probability-measure status still requires
separate positivity and finiteness of the common mass.
