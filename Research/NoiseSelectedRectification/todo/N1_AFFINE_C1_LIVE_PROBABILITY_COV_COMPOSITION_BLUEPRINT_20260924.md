# N1 affine C1 live probability-COV composition blueprint (2026-09-24)

## Target

For `epsilon > 0`, return one half-radius refinement `Q'` carrying all of:

- the exact measurable-subset COV certificate;
- positive and finite corrected total mass;
- positive and finite live selected total mass;
- `IsProbabilityMeasure` for both literal `affineNormalizeMeasure` values;
- the exact normalized pushforward through
  `affineAlignedPhysicalToSelectedProduct Q'.P`.

## Same-witness construction

1. Destruct `exists_halfRadius_liveNormalizedMeasureCOV_pos` once.  This fixes
   `Q'`, its retained allocation, half-radius identity, containment, subset
   COV, and both mass-positivity facts.
2. Instantiate `integrableOn_physicalGaussianLikelihood` on this same `Q'`.
3. Apply `affineCorrectedExplicitCellMeasure_univ_lt_top_of_integrableOn` to
   obtain corrected-mass finiteness.
4. Recover the exact unnormalized map equality from the same subset-COV
   certificate and the global measurability of the literal selected map.
5. Transfer finiteness to the live measure using `hsubset.total_mass`; retain
   the already proved live positivity on the same objects.
6. Apply `affineNormalizeMeasure_probability_COV_package` to the exact map,
   corrected measure, live measure, and source mass certificates.

No independently selected refinement is identified with `Q'`.
