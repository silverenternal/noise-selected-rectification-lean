# Evidence: affine live-correction realisation

Source module:

`Research/NoiseSelectedRectification/N1AffineLiveCorrectionRealization20260924.lean`

Static declarations supplied:

- `affineAlignedPhysicalCorrection_eq_ofReal_realCorrection`;
- `affineAlignedPhysicalCorrection_pos`;
- `affineAlignedPhysicalCorrection_ne_top`;
- `continuous_affineAlignedPhysicalRealCorrection`;
- `measurable_affineAlignedPhysicalCorrection`;
- `affineAlignedPhysicalCorrection_eq_iff_realCorrection_eq`;
- `correction_pairwise_constant_on_cell_iff_real`;
- `affineAlignedPhysicalRealCorrection_eq_constant_mul_exp_mismatch`;
- `correction_pairwise_constant_on_cell_iff_logMismatch`.

Verification status: **passed and registered**.  Focused replay exited `0`;
all seven printed declarations use only `propext`, `Classical.choice`, and
`Quot.sound`.  The aggregate build completed 9,991 jobs; the trusted source
scan passed, and the transitive audit checked 16,307 VPSP declarations.  No
constancy of the displayed log mismatch is claimed.
