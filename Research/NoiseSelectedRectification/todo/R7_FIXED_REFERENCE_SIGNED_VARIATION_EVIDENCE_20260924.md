# R7 fixed-reference signed-variation evidence

Status: **completed fixed-reference middleware; Jordan/setwise closing bridge
remains open.**

`R7FixedReferenceSignedVariationBridge20260924.lean` proves:

- `realDensitySignedHalfVariation_eq_half_l1`;
- `realDensityMeasure_signed_sub_eq` under integrability and pointwise
  nonnegativity;
- `realDensitySignedHalfVariation_eq_physicalDensityTV` for the project
  half-(L^1) functional.

Focused validation: `lake env lean
Research/NoiseSelectedRectification/R7FixedReferenceSignedVariationBridge20260924.lean`
passed with only `propext`, `Classical.choice`, and `Quot.sound` for all three
declarations. Registration and full replay are recorded after their run.

Registered replay: `lake build` completed successfully (9,811 jobs);
`NSRTrustedBoundary.lean` checked 14,525 declarations and the boundary script
passed. Coverage snapshot
`NSR_AUDIT_COVERAGE_SNAPSHOT_20260924_fixed_reference_signed_variation.json`:
542 cited / 1,161 closure / 0 missing / 0 uncovered; SHA-256
`0980174a17452c7ee1abd77a76b0b5af5342bb805ab65c57a260299b77620225`.
