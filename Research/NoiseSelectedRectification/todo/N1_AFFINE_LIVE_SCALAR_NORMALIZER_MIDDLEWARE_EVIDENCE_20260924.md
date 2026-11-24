# N1 affine live scalar-normalizer middleware evidence (2026-09-24)

Lean module:

`Research/NoiseSelectedRectification/N1AffineLiveScalarNormalizerMiddleware20260924.lean`

Checked declarations include:

- `affineExplicitFibrewisePhysicalWeight_pos`;
- `affineExplicitFibrewisePhysicalWeight_ne_top`;
- `affineAlignedPhysicalCorrection_mul_explicit`;
- `lintegral_correction_mul_explicit_eq_alignedPhysicalWeight`;
- `correction_constant_on_cell_iff`;
- `lintegral_liveSelected_eq_constant_mul_explicit`;
- `normalized_alignedPhysicalWeight_eq_normalized_explicit_of_constant`.

Focused replay:

```text
lake env lean \
  Research/NoiseSelectedRectification/N1AffineLiveScalarNormalizerMiddleware20260924.lean
```

Result: success.  Printed axiom dependencies are only `propext`,
`Classical.choice`, and `Quot.sound`; no `sorryAx` appears.

The module is registered in the main target and transitive trust import.  The
registered build completed 9,987 jobs; the trusted-boundary source scan
passed, and the transitive audit checked 16,239 VPSP declarations.  The
correction has not been proved constant for the live model, so this node does
not identify the two unnormalised densities unconditionally.
